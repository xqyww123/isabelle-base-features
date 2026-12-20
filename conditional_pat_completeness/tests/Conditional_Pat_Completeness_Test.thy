theory Conditional_Pat_Completeness_Test
  imports Main
begin

section \<open>Definitions\<close>

function quot :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "quot m n = (if m < n then 0 else Suc (quot (m - n) n))" if "n \<noteq> 0"
| "quot m 0 = undefined"
  by pat_completeness auto
termination by lexicographic_order

text \<open>conditions beside constructor patterns\<close>

function gd :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "gd m 0 = 0" if "0 < m"
| "gd m (Suc n) = gd m n + m" if "0 < m"
| "gd m n = undefined" if "m = 0"
  by pat_completeness auto
termination by lexicographic_order

function mx :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "mx m 0 = 0"
| "mx m (Suc n) = mx m n" if "5 < m"
| "mx m (Suc n) = Suc (mx m n)" if "m \<le> 5"
  by pat_completeness auto
termination by lexicographic_order

text \<open>a variable that only a condition mentions\<close>

function half :: "nat \<Rightarrow> nat" where
  "half n = n div 2" if "n = 2 * k"
| "half n = 0" if "odd n"
  by pat_completeness (auto elim: evenE)
termination by lexicographic_order

text \<open>mutual recursion\<close>

function ev :: "nat \<Rightarrow> bool" and od :: "nat \<Rightarrow> bool" where
  "ev n = True" if "n = 0"
| "ev n = od (n - 1)" if "0 < n"
| "od 0 = False"
| "od (Suc n) = ev n"
  by pat_completeness auto
termination by lexicographic_order

text \<open>@{method induction_schema} uses the same code\<close>

lemma "P x" if "P 0" "\<And>n. P n \<Longrightarrow> P (Suc n)" for P and x :: nat
  using that by induction_schema (pat_completeness, lexicographic_order)


section \<open>The goals left\<close>

ML \<open>
(*the goals the method leaves on prop t, NONE where it fails*)
fun goals_left ctxt t =
  Goal.init (Thm.cterm_of ctxt t)
  |> Pat_Completeness.pat_completeness_tac ctxt 1
  |> Seq.pull |> Option.map (Thm.prems_of o #1);

fun leaves ctxt t goals =
  (case goals_left ctxt t of
    SOME left => eq_list (op aconv) (left, goals)
  | NONE => false);

fun fails ctxt t = is_none (goals_left ctxt t);
\<close>

text \<open>without conditions: all proved, or failure\<close>

ML \<open>
val _ = \<^assert> (leaves \<^context>
  \<^prop>\<open>\<And>P x. (x = (0::nat) \<Longrightarrow> P) \<Longrightarrow> (\<And>n. x = Suc n \<Longrightarrow> P) \<Longrightarrow> P\<close> []);
val _ = \<^assert> (fails \<^context>
  \<^prop>\<open>\<And>P x. (x = (0::nat) \<Longrightarrow> P) \<Longrightarrow> P\<close>);
\<close>

text \<open>with conditions: in the order of the constructors, as disjunctions\<close>

ML \<open>
val _ = \<^assert> (leaves \<^context>
  \<^prop>\<open>\<And>P xs y. (\<And>x xs' y'. xs = x # xs' \<Longrightarrow> y = y' \<Longrightarrow> x < y' \<Longrightarrow> P) \<Longrightarrow>
    (\<And>x xs' y'. xs = x # xs' \<Longrightarrow> y = y' \<Longrightarrow> y' < x \<Longrightarrow> P) \<Longrightarrow>
    (\<And>y'. xs = [] \<Longrightarrow> y = y' \<Longrightarrow> y' = (3::nat) \<Longrightarrow> P) \<Longrightarrow> P\<close>
  [\<^prop>\<open>\<And>y. y = (3::nat)\<close>, \<^prop>\<open>\<And>y a. a < (y::nat) \<or> y < a\<close>]);
\<close>

text \<open>a constructor case that no equation matches\<close>

ML \<open>
val _ = \<^assert> (fails \<^context>
  \<^prop>\<open>\<And>P x. (\<And>n. x = Suc n \<Longrightarrow> 0 < n \<Longrightarrow> P) \<Longrightarrow> P\<close>);
\<close>

text \<open>
  A case that binds a variable of the conclusion under the same name concludes something else: taking
  it for the conclusion would leave a false goal here.
\<close>

ML \<open>
val _ = \<^assert> (fails \<^context>
  \<^prop>\<open>\<And>(Q::nat \<Rightarrow> bool) x y. (x = (0::nat) \<Longrightarrow> Q y) \<Longrightarrow> (\<And>y. x = Suc y \<Longrightarrow> Q y) \<Longrightarrow>
    (\<And>n. x = n + 1 \<Longrightarrow> Q y) \<Longrightarrow> Q y\<close>);
\<close>

text \<open>Splitting on the thesis permits an unconditional proof, but not its generalisation.\<close>

ML \<open>
val _ = \<^assert> (fails \<^context>
  \<^prop>\<open>\<And>P::bool. (False \<Longrightarrow> P = True \<Longrightarrow> P) \<Longrightarrow> (P = False \<Longrightarrow> P) \<Longrightarrow> P\<close>);
val _ = \<^assert> (leaves \<^context>
  \<^prop>\<open>\<And>P::bool. (P = True \<Longrightarrow> P) \<Longrightarrow> (P = False \<Longrightarrow> P) \<Longrightarrow> P\<close> []);
\<close>

text \<open>Eta-equivalent discriminators and conclusions\<close>

lemma
  "(g f = True \<Longrightarrow> P) \<Longrightarrow> (g (\<lambda>n. f n) = False \<Longrightarrow> P) \<Longrightarrow> P"
  "(x = True \<Longrightarrow> g f) \<Longrightarrow> (x = False \<Longrightarrow> g (\<lambda>n. f n)) \<Longrightarrow> g f"
  for f :: "nat \<Rightarrow> nat" and g :: "(nat \<Rightarrow> nat) \<Rightarrow> bool"
  by (pat_completeness)+

text \<open>a conclusion that is not a variable\<close>

lemma
  "\<And>(Q::nat \<Rightarrow> bool) x. (x = 0 \<Longrightarrow> Q x) \<Longrightarrow> (\<And>n. x = Suc n \<Longrightarrow> 3 < n \<Longrightarrow> Q x) \<Longrightarrow>
    (\<And>n. x = Suc n \<Longrightarrow> n \<le> 3 \<Longrightarrow> Q x) \<Longrightarrow> Q x"
  by pat_completeness auto


section \<open>Constructors registered under the assumption of a locale\<close>

typedecl t
consts A :: t B :: t

locale two =
  assumes AB: "A \<noteq> B" and exhaust: "x = A \<or> x = B"
begin

free_constructors case_two for A | B
  using AB exhaust by auto

ML \<open>
val _ = \<^assert> (leaves \<^context>
  \<^prop>\<open>\<And>P x. (x = A \<Longrightarrow> P) \<Longrightarrow> (x = B \<Longrightarrow> P) \<Longrightarrow> P\<close> []);
val _ = \<^assert> (leaves \<^context>
  \<^prop>\<open>\<And>P x k. (\<And>k'. x = A \<Longrightarrow> k = k' \<Longrightarrow> 0 < k' \<Longrightarrow> P) \<Longrightarrow> (\<And>k'. x = A \<Longrightarrow> k = k' \<Longrightarrow> k' = (0::nat) \<Longrightarrow> P) \<Longrightarrow>
    (\<And>k'. x = B \<Longrightarrow> k = k' \<Longrightarrow> P) \<Longrightarrow> P\<close>
  [\<^prop>\<open>\<And>k. 0 < (k::nat) \<or> k = 0\<close>]);
\<close>

end

end
