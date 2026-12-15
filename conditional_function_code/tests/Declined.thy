theory Declined
  imports Test_Lib
begin

text \<open>In every case here the code equations are those of stock Isabelle.\<close>

section \<open>Conditions that are not executable\<close>

inductive evi :: "nat \<Rightarrow> bool" where
  "evi 0"
| "evi n \<Longrightarrow> evi (Suc (Suc n))"

definition c_inductive :: "nat \<Rightarrow> nat"
  where "c_inductive n = n div 2" if "evi n"

definition c_declined :: "nat \<Rightarrow> nat"
  where "c_declined n = n" if "c_inductive n = 1"

definition c_some :: "nat set \<Rightarrow> nat"
  where "c_some A = 1" if "(SOME x. x \<in> A) = 0"

definition c_ex :: "nat \<Rightarrow> nat"
  where "c_ex n = 1" if "\<exists>k. n = 2 * k"

definition c_finite :: "nat set \<Rightarrow> nat"
  where "c_finite A = card A" if "finite A"

ML \<open>
  List.app (fn (c, thm, reason) =>
   (Test_Lib.check_eqns \<^context> c [];
    Test_Lib.check_declined \<^context> c [thm] reason))
   [(\<^const_name>\<open>c_inductive\<close>, @{thm c_inductive_def}, "No code equations for evi"),
    (\<^const_name>\<open>c_declined\<close>, @{thm c_declined_def}, "No code equations for c_inductive"),
    (\<^const_name>\<open>c_some\<close>, @{thm c_some_def}, "No code equations for Eps"),
    (\<^const_name>\<open>c_ex\<close>, @{thm c_ex_def}, "nat not of sort enum"),
    (\<^const_name>\<open>c_finite\<close>, @{thm c_finite_def}, "nat not of sort finite")];
  Test_Lib.check_failure \<^context> "No code equations for c_inductive" \<^term>\<open>c_inductive 4\<close>;
\<close>

text \<open>The unconditional equations of a function stay, and evaluate.\<close>

function mixed :: "nat \<Rightarrow> nat" where
  "mixed 0 = 7"
| "mixed (Suc n) = 1" if "evi n"
| "mixed (Suc n) = 2" if "\<not> evi n"
  by (atomize_elim, metis not0_implies_Suc, auto)
termination by lexicographic_order

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>mixed\<close> [\<^prop>\<open>mixed 0 = 7\<close>]\<close>

lemma "mixed 0 = 7" by eval


section \<open>Variables that occur only in a condition\<close>

text \<open>\<open>x\<close> is also the name of the variables that the derivation makes.\<close>

definition v_term :: "nat \<Rightarrow> nat"
  where "v_term n = 1" if "n = 2 * x"

definition v_type :: "nat \<Rightarrow> nat"
  where "v_type n = n" if "card (UNIV :: 'b set) = 1"

context
  fixes c :: nat
  assumes "0 < c"
begin

definition v_context :: "nat \<Rightarrow> nat"
  where "v_context n = n + 1"

end

ML \<open>
  List.app (fn (c, thm, reason) =>
   (Test_Lib.check_eqns \<^context> c [];
    Test_Lib.check_declined \<^context> c [thm] reason))
   [(\<^const_name>\<open>v_term\<close>, @{thm v_term_def}, "Free variables on right hand side"),
    (\<^const_name>\<open>v_type\<close>, @{thm v_type_def}, "Free type variables on right hand side"),
    (\<^const_name>\<open>v_context\<close>, @{thm v_context_def}, "Free variables on right hand side")]
\<close>

function v_mixed :: "nat \<Rightarrow> nat" where
  "v_mixed (Suc n) = 7" if "n = 2 * k"
| "v_mixed n = 7"
  by auto
termination by lexicographic_order

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>v_mixed\<close> [\<^prop>\<open>v_mixed n = 7\<close>]\<close>


section \<open>Shapes\<close>

definition s_const :: nat
  where "s_const = 5" if "(3::nat) < 4"

function s_numeral :: "int \<Rightarrow> int" where
  "s_numeral 0 = 0"
| "s_numeral n = 1" if "n \<noteq> 0"
  by atomize_elim auto
termination by lexicographic_order

function s_numeral_nat :: "nat \<Rightarrow> nat" where
  "s_numeral_nat 5 = 0"
| "s_numeral_nat n = 1" if "n \<noteq> 5"
  by atomize_elim auto
termination by lexicographic_order

function s_partial :: "(nat \<Rightarrow> nat) \<Rightarrow> nat" where
  "s_partial Suc = 1"
| "s_partial f = 0" if "f \<noteq> Suc"
  by atomize_elim auto
termination by lexicographic_order

function s_linear :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "s_linear n n = 1"
| "s_linear m n = 0" if "m \<noteq> n"
  by atomize_elim auto
termination by lexicographic_order

definition s_meta :: "nat \<Rightarrow> nat"
  where "s_meta n = n" if "\<And>k. n \<le> k"

definition s_prop :: "prop \<Rightarrow> nat \<Rightarrow> nat"
  where "s_prop P n = n" if "0 < n"

definition s_tag :: "nat \<Rightarrow> prop \<Rightarrow> prop"
  where "s_tag n P \<equiv> PROP P" if "0 < n"

ML \<open>
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_prop\<close> @{thms s_prop_def} "Not a HOL type";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_tag\<close> @{thms s_tag_def} "Not a HOL type";
\<close>

ML \<open>
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_const\<close> @{thms s_const_def} "No arguments";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_numeral\<close> @{thms s_numeral.simps}
    "Non-constructor pattern";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_numeral_nat\<close> @{thms s_numeral_nat.simps}
    "Non-constructor pattern";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_partial\<close> @{thms s_partial.simps}
    "Non-constructor pattern";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_linear\<close> @{thms s_linear.simps}
    "Non-linear pattern";
  Test_Lib.check_declined \<^context> \<^const_name>\<open>s_meta\<close> @{thms s_meta_def}
    "Condition is not a HOL formula";
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>s_const\<close> [];
\<close>

end
