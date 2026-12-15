theory Evaluators
  imports Derived Targets
begin

text \<open>Arguments that no condition covers\<close>

ML \<open>
  Test_Lib.check_failure \<^context> "half" \<^term>\<open>half 3\<close>;
  Test_Lib.check_failure \<^context> "mem" \<^term>\<open>mem (3::nat) [1, 2]\<close>;
  Test_Lib.check_failure \<^context> "cx_fun" \<^term>\<open>cx_fun 0 3\<close>;
\<close>

text \<open>Normalization by evaluation, on terms with a free variable\<close>

ML \<open>
  List.app (fn (t, u) => Test_Lib.check_nbe \<^context> t u)
   [(\<^term>\<open>[half 4, x]\<close>, \<^term>\<open>[2, x :: nat]\<close>),
    (\<^term>\<open>[half 3, x]\<close>, \<^term>\<open>[Code.abort STR ''half'' (\<lambda>_. half) 3, x]\<close>),
    (\<^term>\<open>[half x]\<close>, \<^term>\<open>[half x]\<close>),
    (\<^term>\<open>[mem (3::nat) [1, 3], xs]\<close>, \<^term>\<open>[[1::nat], xs]\<close>),
    (\<^term>\<open>[mem (3::nat) [1, 2], xs]\<close>,
      \<^term>\<open>[Code.abort STR ''mem'' (\<lambda>_. mem) (3::nat) [1, 2], xs]\<close>),
    (\<^term>\<open>[gcd2 12 18, x]\<close>, \<^term>\<open>[6, x :: nat]\<close>),
    (\<^term>\<open>[cx_fun 0 3, x]\<close>,
      \<^term>\<open>[Code.abort STR ''cx_fun'' (\<lambda>_. cx_fun) 0 3, x]\<close>)]
\<close>

text \<open>\<^theory_text>\<open>code_simp\<close>\<close>

lemma "half 4 = 2" by code_simp

ML \<open>
  Test_Lib.check_simp \<^context> \<^term>\<open>half 4\<close> \<^term>\<open>2 :: nat\<close>;
  Test_Lib.within_limit (Code_Simp.dynamic_value \<^context>) \<^term>\<open>half 3\<close>;
  Test_Lib.within_limit (Code_Simp.dynamic_value \<^context>) \<^term>\<open>cx_fun 0 3\<close>;
\<close>

text \<open>Quickcheck\<close>

lemma "half n < 2" if "even n"
  quickcheck[exhaustive, expect = counterexample] oops

lemma "gcd2 x y \<le> x + y"
  quickcheck[exhaustive, expect = no_counterexample] oops

lemma "gcd2 x y = 1" if "x \<noteq> 0" "y \<noteq> 0"
  quickcheck[exhaustive, expect = counterexample] oops

end
