# conditional_function_code

Isabelle's code generator takes only unconditional equations. A constant defined with conditions, such
as

```isabelle
definition half :: "nat ⇒ nat"
  where "half n = n div 2" if "even n"
```

therefore has no code equations in stock Isabelle, and `value "half 4"`, the proof method `eval`,
`quickcheck` and `export_code` fail with `No code equations for half`. A `function` with conditions on
some equations has only the others, and evaluation stops with `exception Match` where they do not apply.

With this feature Isabelle derives the missing code equation by itself:

```isabelle
half n = (if even n then n div 2 else Code.abort STR ''half'' (λ_. half) n)
```

`half 4` evaluates to `2`. For `half 3`, where the condition does not hold, generated code raises an
exception that names `half`. The theorems you wrote stay as they are, and no fact is added. It works for
`definition`, for `function`, and for every other package that declares its equations to the code
generator.

## When Isabelle still has no code equations

- A condition cannot be executed, for example `∃k. n = 2 * k` on `nat`, or an inductive predicate without
  `code_pred`. This is decided where the constant is defined: code equations that a condition gets later do
  not help. State the equation yourself then, with `if` and `[code]`.
- A condition contains a variable that does not occur in the arguments, such as `k` in `f n = 1` if
  `n = 2 * k`.
- A pattern is not built from constructors (the numeral in `f 0 = …` on `int`), or contains a variable
  twice.
- The constant has no arguments.

## What else to know

- The assumptions of an unnamed `context` are conditions of every definition in it, and are tested at run
  time. So a definition that does not use all variables of the assumptions has no code equations, as in stock
  Isabelle.
- If a right side cannot be executed, no equation of the constant evaluates, as with `fun`. In stock Isabelle
  the equations of a `function` that have no condition still do.
- `export_code _` and `export_code Thy._` leave out the constants whose code equation contains `Code.abort`,
  and all constants that use them. Stock Isabelle exports such a `function` if some of its equations have no
  condition. Export them by name.
- `[code]` on a theorem with conditions is still refused with a warning.
- `quickcheck` stops with the exception when it tries an argument outside the condition of a `definition`.
- `value` on a term with free variables does not terminate when it meets a constant whose conditions are false
  for every argument.

[`details.md`](https://github.com/xqyww123/isabelle-base-features/blob/main/conditional_function_code/details.md)
explains how the equations are derived.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/conditional_function_code/<m>`, where `<m>` is the last number of the package's
version: version `2026.0.1` was made from `Isabelle2026/conditional_function_code/1`.
