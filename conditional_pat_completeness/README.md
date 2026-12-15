# conditional_pat_completeness

`function` takes equations with conditions, such as

```isabelle
function clip :: "nat ⇒ nat ⇒ nat" where
  "clip m n = m" if "m ≤ n"
| "clip m n = n" if "n < m"
  by pat_completeness auto
```

and then asks for a proof that the equations cover all arguments. Isabelle's method
`pat_completeness`, which proves this for equations without conditions, cannot handle conditions.
With this feature it can: it splits the arguments along the patterns, as always, and where only
equations with conditions match, it leaves the goal that one of their conditions holds. Here that is
`⋀a b. a ≤ b ∨ b < a`, which `auto` proves. If the conditions leave an argument out, the goal shows
which: with `m < n` as the first condition, it is `⋀a b. a < b ∨ b < a`, false where the two are equal.

Goals without conditions are proved as before. Where the method used to raise an exception, it now
fails.

## Sources

The Isabelle sources a version of this package was made from are a tag of
[isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/conditional_pat_completeness/<m>`, where `<m>` is the last number of the package's
version: version `2026.0.1` was made from `Isabelle2026/conditional_pat_completeness/1`.
