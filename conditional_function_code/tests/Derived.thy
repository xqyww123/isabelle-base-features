theory Derived
  imports Test_Lib
begin

section \<open>Definitions\<close>

definition half :: "nat \<Rightarrow> nat"
  where "half n = n div 2" if "even n"

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>half\<close>
  [\<^prop>\<open>half n = (if even n then n div 2 else Code.abort STR ''half'' (\<lambda>_. half) n)\<close>]\<close>

lemma "half 4 = 2" by eval


subsection \<open>Conditions\<close>

text \<open>A premise that is a conjunction, several premises, polymorphism\<close>

definition conj1 :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where "conj1 m n = m" if "0 < m \<and> m < n"

definition conj3 :: "nat \<Rightarrow> nat \<Rightarrow> nat"
  where "conj3 m n = m" if "0 < m \<and> m < n" "even m" "m < 9 \<and> (n < 20 \<and> n \<noteq> 4)"

definition mem :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list"
  where "mem x xs = removeAll x xs" if "x \<in> set xs"

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>conj1\<close>
    [\<^prop>\<open>conj1 m n = (if 0 < m \<and> m < n then m else Code.abort STR ''conj1'' (\<lambda>_. conj1) m n)\<close>];
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>conj3\<close>
    [\<^prop>\<open>conj3 m n =
      (if (0 < m \<and> m < n) \<and> even m \<and> m < 9 \<and> n < 20 \<and> n \<noteq> 4 then m
       else Code.abort STR ''conj3'' (\<lambda>_. conj3) m n)\<close>];
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>mem\<close>
    [\<^prop>\<open>mem x xs =
      (if x \<in> set xs then removeAll x xs else Code.abort STR ''mem'' (\<lambda>_. mem) x xs)\<close>];
\<close>

lemma "conj1 2 7 = 2" "conj3 2 7 = 2" "mem (3::nat) [1, 3] = [1]" by eval+

text \<open>A condition on a constant that is implemented only by \<^theory_text>\<open>code_printing\<close>\<close>

axiomatization positive :: "integer \<Rightarrow> bool"

code_printing constant positive \<rightharpoonup> (Eval) "!(fn x => (0 : int) < x)"

definition printed_cond :: "integer \<Rightarrow> integer"
  where "printed_cond n = n" if "positive n"

ML \<open>Test_Lib.check_value \<^context> \<^term>\<open>printed_cond 3\<close> \<^term>\<open>3 :: integer\<close>\<close>


subsection \<open>Notation and \<^theory_text>\<open>code_printing\<close>\<close>

text \<open>The printing is wrong on purpose, to show that it is used.\<close>

definition printed :: "integer \<Rightarrow> integer \<Rightarrow> integer"
  where "0 \<le> m \<Longrightarrow> 0 < n \<Longrightarrow> printed m n \<equiv> m + n"

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>printed\<close>
    [\<^prop>\<open>printed m n =
      (if 0 \<le> m \<and> 0 < n then m + n else Code.abort STR ''printed'' (\<lambda>_. printed) m n)\<close>];
  Test_Lib.check_value \<^context> \<^term>\<open>printed 1 2\<close> \<^term>\<open>3 :: integer\<close>;
\<close>

code_printing constant printed \<rightharpoonup> (Eval) "!(fn m => fn n => (100 : int) + m + n)"

ML \<open>Test_Lib.check_value \<^context> \<^term>\<open>printed 1 2\<close> \<^term>\<open>103 :: integer\<close>\<close>


subsection \<open>Right sides that are abstractions over a variable function\<close>

definition comp1 :: "('b \<Rightarrow> 'c) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'c"
  where "comp1 f g n = (\<lambda>x. f (g x))" if "0 < n"

definition comp2 :: "('b \<Rightarrow> 'c) \<Rightarrow> ('a \<Rightarrow> 'b) \<Rightarrow> nat \<Rightarrow> 'a \<Rightarrow> 'c"
  where "comp2 f g n \<equiv> (\<lambda>x. f (g x))" if "0 < n"

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>comp1\<close>
    [\<^prop>\<open>comp1 f g n =
      (if 0 < n then \<lambda>x. f (g x) else Code.abort STR ''comp1'' (\<lambda>_. comp1) f g n)\<close>];
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>comp2\<close>
    [\<^prop>\<open>comp2 f g n =
      (if 0 < n then \<lambda>x. f (g x) else Code.abort STR ''comp2'' (\<lambda>_. comp2) f g n)\<close>];
\<close>

lemma "comp1 Suc Suc 1 2 = 4" "comp2 Suc Suc 1 2 = 4" by eval+


subsection \<open>Right sides are not checked\<close>

definition root :: "real \<Rightarrow> real"
  where "root x = sqrt x" if "0 < x"

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>root\<close>
    [\<^prop>\<open>root x = (if 0 < x then sqrt x else Code.abort STR ''root'' (\<lambda>_. root) x)\<close>];
\<close>

text \<open>The callee gets its code equation later.\<close>

definition callee :: "nat \<Rightarrow> nat"
  where "callee n = (SOME m. m = n)"

definition caller :: "nat \<Rightarrow> nat"
  where "caller n = callee n" if "even n"

ML \<open>Test_Lib.check_failure \<^context> "No code equations for Eps" \<^term>\<open>caller 4\<close>\<close>

lemma callee_code [code]: "callee n = n"
  by (simp add: callee_def)

lemma "caller 4 = 4" by eval


subsection \<open>A name with a symbol\<close>

definition \<phi>_even :: "nat \<Rightarrow> nat"
  where "\<phi>_even n = n" if "even n"

lemma "\<phi>_even 4 = 4" by eval

ML \<open>Test_Lib.check_failure \<^context> "<phi>_even" \<^term>\<open>\<phi>_even 3\<close>\<close>


section \<open>Functions\<close>

text \<open>The same patterns\<close>

function md :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "md m n = (if n < m then n else md m (n - m))" if "0 < m"
| "md m n = n" if "m = 0"
  by auto
termination by (relation "measure snd") auto

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>md\<close>
  [\<^prop>\<open>md m n =
    (if 0 < m then if n < m then n else md m (n - m)
     else if m = 0 then n else Code.abort STR ''md'' (\<lambda>_. md) m n)\<close>]\<close>

lemma "md 3 10 = 1" "md 0 5 = 5" by eval+

text \<open>Different patterns, the general equation last or first\<close>

function ml :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ml m 0 = 0" if "0 < m"
| "ml m (Suc n) = ml m n + m" if "0 < m"
| "ml m n = 1" if "m = 0"
  by atomize_elim (auto, metis neq0_conv old.nat.exhaust)
termination by (relation "measure snd") auto

function ml' :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "ml' m n = 1" if "m = 0"
| "ml' m 0 = 0" if "0 < m"
| "ml' m (Suc n) = ml' m n + m" if "0 < m"
  by atomize_elim (auto, metis neq0_conv old.nat.exhaust)
termination by (relation "measure snd") auto

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>ml\<close>
    [\<^prop>\<open>ml m 0 =
      (if 0 < m then 0 else if m = 0 then 1 else Code.abort STR ''ml'' (\<lambda>_. ml) m 0)\<close>,
     \<^prop>\<open>ml m (Suc n) =
      (if 0 < m then ml m n + m
       else if m = 0 then 1 else Code.abort STR ''ml'' (\<lambda>_. ml) m (Suc n))\<close>];
\<close>

lemma "ml 3 4 = 12" "ml 0 4 = 1" "ml' 3 4 = 12" "ml' 0 0 = 1" by eval+

text \<open>Some equations unconditional: the example of the functions tutorial\<close>

function gcd2 :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gcd2 x 0 = x"
| "gcd2 0 y = y"
| "x < y \<Longrightarrow> gcd2 (Suc x) (Suc y) = gcd2 (Suc x) (y - x)"
| "\<not> x < y \<Longrightarrow> gcd2 (Suc x) (Suc y) = gcd2 (x - y) (Suc y)"
  by (atomize_elim, auto, arith)
termination by lexicographic_order

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>gcd2\<close>
  [\<^prop>\<open>gcd2 0 0 = 0\<close>,
   \<^prop>\<open>gcd2 (Suc x) 0 = Suc x\<close>,
   \<^prop>\<open>gcd2 0 (Suc y) = Suc y\<close>,
   \<^prop>\<open>gcd2 (Suc x) (Suc y) =
    (if x < y then gcd2 (Suc x) (y - x)
     else if \<not> x < y then gcd2 (x - y) (Suc y)
     else Code.abort STR ''gcd2'' (\<lambda>_. gcd2) (Suc x) (Suc y))\<close>]\<close>

lemma "gcd2 6 4 = 2" "gcd2 12 18 = 6" "gcd2 0 5 = 5" by eval+

text \<open>An unconditional equation after a conditional one that also applies\<close>

function abs_diff :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "abs_diff m n = m - n" if "n \<le> m"
| "abs_diff m n = (m - n) + (n - m)"
  by auto
termination by lexicographic_order

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>abs_diff\<close>
  [\<^prop>\<open>abs_diff m n = (if n \<le> m then m - n else (m - n) + (n - m))\<close>]\<close>

lemma "abs_diff 7 2 = 5" "abs_diff 2 7 = 5" by eval+

text \<open>Overlapping conditions\<close>

function ab :: "int \<Rightarrow> int" where
  "ab x = x" if "0 \<le> x"
| "ab x = - x" if "x \<le> 0"
  by (atomize_elim, auto)
termination by lexicographic_order

lemma "ab (- 5) = 5" "ab 0 = 0" "ab 7 = 7" by eval+

text \<open>Mutual recursion\<close>

function ev :: "nat \<Rightarrow> bool" and od :: "nat \<Rightarrow> bool" where
  "ev 0 = True"
| "ev n = od (n - 1)" if "0 < n"
| "od 0 = False"
| "od n = ev (n - 1)" if "0 < n"
  by (atomize_elim, metis gr0I sum.exhaust_sel) auto
termination by (relation "measure (case_sum id id)") auto

lemma "\<not> ev 7" "od 7" by eval+

text \<open>A polymorphic function\<close>

function without :: "'a \<Rightarrow> 'a list \<Rightarrow> 'a list" where
  "without x [] = []"
| "without x (y # ys) = without x ys" if "x = y"
| "without x (y # ys) = y # without x ys" if "x \<noteq> y"
  by (atomize_elim, metis neq_Nil_conv surj_pair) auto
termination by (relation "measure (length \<circ> snd)") auto

lemma "without (2::nat) [1, 2, 3, 2] = [1, 3]" by eval

text \<open>A pattern with the constructor of a record\<close>

record point = xpos :: nat  ypos :: nat

function width :: "point \<Rightarrow> nat" where
  "width \<lparr>xpos = a, ypos = b\<rparr> = b - a" if "a < b"
| "width \<lparr>xpos = a, ypos = b\<rparr> = 0" if "\<not> a < b"
  by (metis (full_types) point.cases) auto
termination by lexicographic_order

ML \<open>
  Test_Lib.check_eqns \<^context> \<^const_name>\<open>width\<close>
    [\<^prop>\<open>width \<lparr>xpos = a, ypos = b\<rparr> =
      (if a < b then b - a else if \<not> a < b then 0
       else Code.abort STR ''width'' (\<lambda>_. width) \<lparr>xpos = a, ypos = b\<rparr>)\<close>]
\<close>

lemma "width \<lparr>xpos = 2, ypos = 5\<rparr> = 3" by eval

text \<open>
  106 equations, each mentions the constant: the code generator must not process all of them again
  at each mention.
\<close>

function keyword :: "string \<Rightarrow> nat" where
  "keyword ''lemma'' = 1"
| "keyword ''theorem'' = 2"
| "keyword s = 0" if "s \<notin> {''lemma'', ''theorem''}"
  by auto
termination by (relation "{}") simp

ML \<open>
  Timeout.apply (seconds 10.0) (fn () =>
    ignore (Conditional_Function_Code.derive \<^theory> \<^const_name>\<open>keyword\<close> @{thms keyword.simps})) ()
\<close>

text \<open>A right side that is not executable: as for \<^theory_text>\<open>fun\<close>\<close>

definition choice :: "nat \<Rightarrow> nat"
  where "choice n = (SOME m. m < n)"

fun plain_choice :: "nat \<Rightarrow> nat" where
  "plain_choice 0 = 0"
| "plain_choice (Suc n) = choice n"

function cond_choice :: "nat \<Rightarrow> nat" where
  "cond_choice 0 = 0"
| "cond_choice (Suc n) = choice n" if "even n"
| "cond_choice (Suc n) = 1" if "odd n"
  by (atomize_elim, metis not0_implies_Suc) auto
termination by lexicographic_order

ML \<open>
  Test_Lib.check_failure \<^context> "No code equations for Eps" \<^term>\<open>plain_choice 0\<close>;
  Test_Lib.check_failure \<^context> "No code equations for Eps" \<^term>\<open>cond_choice 0\<close>;
\<close>


section \<open>Declarations by the user\<close>

definition own :: "nat \<Rightarrow> nat"
  where "own n = n" if "even n"

lemma own_code [code]: "own n = (if even n then n else Code.abort STR ''mine'' (\<lambda>_. own n))"
  by (simp add: own_def)

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>own\<close>
  [\<^prop>\<open>own n = (if even n then n else Code.abort STR ''mine'' (\<lambda>_. own n))\<close>]\<close>

text \<open>A condition that becomes executable later, and the repeated declaration\<close>

axiomatization small :: "nat \<Rightarrow> bool" where small: "small n \<longleftrightarrow> n < 10"

definition late :: "nat \<Rightarrow> nat"
  where "late n = n" if "small n"

ML \<open>Test_Lib.check_eqns \<^context> \<^const_name>\<open>late\<close> []\<close>

declare small [code]

setup \<open>Code.declare_default_eqns_global [(@{thm late_def}, true)]\<close>

lemma "late 4 = 4" by eval


section \<open>Export\<close>

export_code half conj1 conj3 mem caller \<phi>_even md ml ml' gcd2 abs_diff ab ev od without own late
  checking SML OCaml? Haskell? Scala?

end
