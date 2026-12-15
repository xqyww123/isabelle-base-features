theory Targets
  imports Test_Lib
begin

section \<open>Locales\<close>

locale param =
  fixes c :: nat
  assumes c_pos: "0 < c"
begin

definition plus_c :: "nat \<Rightarrow> nat"
  where "plus_c n = n + c"

definition div_c :: "nat \<Rightarrow> nat"
  where "div_c n = n div c" if "even n"

function mod_c :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "mod_c m n = (if n < m then c else mod_c m (n - m))" if "0 < m"
| "mod_c m n = 0" if "m = 0"
  by auto
termination by (relation "measure snd") auto

end

text \<open>No code equations before an interpretation\<close>

ML \<open>List.app (fn c => Test_Lib.check_eqns \<^context> c [])
  [\<^const_name>\<open>param.plus_c\<close>, \<^const_name>\<open>param.div_c\<close>, \<^const_name>\<open>param.mod_c\<close>]\<close>

global_interpretation five: param 5
  defines div_5 = five.div_c and mod_5 = five.mod_c
  by standard simp

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>div_5\<close>
    [\<^prop>\<open>div_5 n = (if even n then n div 5 else Code.abort STR ''div_5'' (\<lambda>_. div_5) n)\<close>];
\<close>

lemma "div_5 10 = 2" "mod_5 3 7 = 5" by eval+

export_code div_5 mod_5 checking SML OCaml? Haskell? Scala?

text \<open>An argument that is no constructor pattern\<close>

interpretation seven: param 7
  by standard simp

ML \<open>List.app (fn c => Test_Lib.check_eqns \<^context> c [])
  [\<^const_name>\<open>param.div_c\<close>, \<^const_name>\<open>param.mod_c\<close>]\<close>

text \<open>Constructor terms as arguments: the last interpretation counts\<close>

interpretation one: param "Suc 0"
  by standard simp

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>param.div_c\<close>
  [\<^prop>\<open>param.div_c (Suc 0) n =
    (if even n then n div Suc 0 else Code.abort STR ''div_c'' (\<lambda>_. param.div_c) (Suc 0) n)\<close>]\<close>

lemma "one.div_c 4 = 4" "one.mod_c 3 7 = 1" by eval+

interpretation two: param "Suc (Suc 0)"
  by standard simp

lemma "two.div_c 4 = 2" "two.mod_c 3 7 = 2" by eval+


subsection \<open>\<^theory_text>\<open>[code]\<close> before an interpretation\<close>

locale param' =
  fixes c :: nat
begin

fun uncond :: "nat \<Rightarrow> nat" where
  "uncond n = n + c"

definition cond :: "nat \<Rightarrow> nat"
  where "cond n = n + c" if "even n"

end

lemma uncond_code [code]: "param'.uncond c n = c + n"
  by (simp add: param'.uncond.simps)

lemma cond_code [code]: "param'.cond c n = (if even n then c + n else param'.cond c n)"
  by (simp add: param'.cond_def)

interpretation one': param' "Suc 0" .

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>param'.uncond\<close>
    [\<^prop>\<open>param'.uncond (Suc 0) n = n + Suc 0\<close>];
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>param'.cond\<close>
    [\<^prop>\<open>param'.cond (Suc 0) n =
      (if even n then n + Suc 0 else Code.abort STR ''cond'' (\<lambda>_. param'.cond) (Suc 0) n)\<close>];
\<close>


section \<open>Unnamed contexts with assumptions\<close>

context
  fixes c :: nat
  assumes c_pos: "0 < c"
begin

definition cx_def :: "nat \<Rightarrow> nat"
  where "cx_def n = n + c"

fun cx_fun :: "nat \<Rightarrow> nat" where
  "cx_fun 0 = c"
| "cx_fun (Suc n) = cx_fun n + c"

primrec cx_rec :: "nat \<Rightarrow> nat" where
  "cx_rec 0 = c"
| "cx_rec (Suc n) = cx_rec n + c"

end

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>cx_def\<close>
    [\<^prop>\<open>cx_def c n = (if 0 < c then n + c else Code.abort STR ''cx_def'' (\<lambda>_. cx_def) c n)\<close>];
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>cx_fun\<close>
    [\<^prop>\<open>cx_fun c 0 = (if 0 < c then c else Code.abort STR ''cx_fun'' (\<lambda>_. cx_fun) c 0)\<close>,
     \<^prop>\<open>cx_fun c (Suc n) =
      (if 0 < c then cx_fun c n + c else Code.abort STR ''cx_fun'' (\<lambda>_. cx_fun) c (Suc n))\<close>];
\<close>

lemma "cx_def 2 3 = 5" "cx_fun 2 3 = 8" "cx_rec 2 3 = 8" by eval+


section \<open>Classes\<close>

class marked = zero +
  fixes mark :: 'a
  assumes mark_nonzero: "mark \<noteq> 0"
begin

definition to_mark :: "'a \<Rightarrow> 'a"
  where "to_mark x = mark" if "x \<noteq> 0"

end

instantiation nat :: marked
begin
definition mark_nat :: nat where "mark_nat = 3"
instance by standard (simp add: mark_nat_def)
end

lemma "to_mark (5::nat) = 3" by eval


section \<open>Instantiations\<close>

class sized_by =
  fixes sz :: "'a \<Rightarrow> nat"

datatype a = A nat | A'
datatype b = B nat

instantiation bool :: sized_by
begin

definition sz_bool :: "bool \<Rightarrow> nat"
  where "sz_bool b = 1" if b

instance ..

end

text \<open>Two types, whose functions are mutually recursive; one has only unconditional equations\<close>

instantiation a and b :: sized_by
begin

function sz_a :: "a \<Rightarrow> nat" and sz_b :: "b \<Rightarrow> nat" where
  "sz_a (A n) = sz_b (B (n - 1))" if "0 < n"
| "sz_a (A n) = 0" if "n = 0"
| "sz_a A' = 1"
| "sz_b (B n) = n"
  by (atomize_elim, metis a.exhaust b.exhaust gr0I sumE) auto
termination
  by (relation "measure (\<lambda>x. case x of Inl _ \<Rightarrow> 1 | Inr _ \<Rightarrow> 0)") auto

instance ..

end

ML \<open>
  fun inst_const thy tyco = Axclass.param_of_inst thy (\<^const_name>\<open>sz\<close>, tyco);
  Test_Lib.check_eqns \<^context> (inst_const \<^theory> \<^type_name>\<open>a\<close>)
    [\<^prop>\<open>sz (A n) =
      (if 0 < n then sz (B (n - 1))
       else if n = 0 then 0 else Code.abort STR ''sz'' (\<lambda>_. sz) (A n))\<close>,
     \<^prop>\<open>sz A' = 1\<close>];
  Test_Lib.check_eqns \<^context> (inst_const \<^theory> \<^type_name>\<open>b\<close>) [\<^prop>\<open>sz (B n) = n\<close>];
\<close>

lemma "sz True = 1" "sz (A 5) = 4" "sz (A 0) = 0" "sz A' = 1" "sz (B 3) = 3" by eval+

text \<open>A condition that is not executable\<close>

instantiation nat :: sized_by
begin

definition sz_nat :: "nat \<Rightarrow> nat"
  where "sz_nat n = n" if "\<exists>k. n = 2 * k"

instance ..

end

ML \<open>Test_Lib.check_eqns \<^context> (inst_const \<^theory> \<^type_name>\<open>nat\<close>) []\<close>

end
