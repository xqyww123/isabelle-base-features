theory Target_Nat
  imports Derived "HOL-Library.Code_Target_Nat"
begin

text \<open>\<^const>\<open>Suc\<close> is no constructor for the code generator here.\<close>

lemma "ml 3 4 = 12" "ml' 3 4 = 12" "gcd2 12 18 = 6" "od 7" by eval+

function tri :: "nat \<Rightarrow> nat \<Rightarrow> nat" where
  "tri m 0 = 0"
| "tri m (Suc n) = Suc n + tri m n" if "0 < m"
| "tri m (Suc n) = 0" if "m = 0"
  by (atomize_elim, metis gr0I old.nat.exhaust surj_pair) auto
termination by (relation "measure snd") auto

lemma "tri 1 4 = 10" "tri 0 4 = 0" by eval+

export_code ml ml' gcd2 od tri checking SML OCaml? Haskell? Scala?

end
