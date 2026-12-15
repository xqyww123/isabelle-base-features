# conditional_function_code: how the code equations are derived

## Where

Every package declares the equations of a new constant to the code generator as *default* code equations.
All these declarations go through `prep_eqns` in `src/Pure/Isar/code.ML`, which drops a theorem with
premises without a message. `definition` declares its equation inside Pure, so the hook is there:

- `src/Pure/Isar/code.ML`: `Code.set_prep_default_eqns` installs a function on lists of default code equations.
  A declaration in which some theorem has premises goes through that function first; all others do not.
- `src/HOL/Tools/conditional_function_code.ML` (new): the derivation, `structure Conditional_Function_Code`.
- `src/HOL/String.thy`: loads that file after the `code_printing` of `Code.abort` and installs it. Constants
  declared earlier in HOL are not affected.
- `src/Tools/Code/code_thingol.ML`: the equations of a constant are processed only at its first occurrence. Stock
  Isabelle processes them again at every occurrence, and the derived equations mention their own constant in the
  `Code.abort` branch.

## The derivation

The theorems of one declaration are grouped by the constant under which the code generator registers them; in an
`instantiation` that is the instance, not the class parameter. Each group that contains conditions is replaced
by unconditional equations:

1. Several premises of a theorem become one conjunction.
2. The arguments are split on constructors until each piece is an instance of, or disjoint from, every pattern.
3. For each piece, the equations that apply, in the order written and up to the first unconditional one, become one
   equation with an `if` for each condition. If the last one has a condition, `Code.abort` follows.

The proof is plain inference with fixed lemmas. `Code.abort s g` equals `g ()`, so the last branch needs no
knowledge about the uncovered arguments.

`Code.abort` is applied to the constant alone, `Code.abort s (λ_. half) n` and not `Code.abort s (λ_. half n)`:
normalization by evaluation, which `value` uses for terms with free variables, would unfold `half n` under the
abstraction without end.

## Which conditions are accepted

Before the equations are registered, the same equations with trivial right sides (`half n` for `n div 2`) are
declared on a copy of the theory, and the code generator produces code for the constant there. If that fails, the
declaration goes on as in stock Isabelle. So only the conditions have to be executable: a right side that is not
makes evaluation fail with the usual message, as for an unconditional definition.

`Conditional_Function_Code.derive` returns the derived theorems or the reason why there are none:

```isabelle
ML ‹Conditional_Function_Code.derive \<^theory> \<^const_name>‹half› @{thms half_def}›
```

## Locales

A constant defined in a locale has no code equations until an interpretation, with or without this feature. The
declaration is applied at each interpretation, with the locale's parameters instantiated; use
`global_interpretation … defines` to get constants with usable code equations.

As for an unconditional definition, an interpretation whose arguments are variables or constructor terms
replaces a `[code]` equation stated earlier for the locale's constant; state it after the interpretation.

## Tests

`tests/` holds the session `Conditional_Function_Code_Test`: `Derived`, `Declined`, `Targets` (locales, contexts,
classes, instantiations), `Evaluators` (uncovered arguments, normalization by evaluation, `code_simp`,
`quickcheck`) and `Target_Nat`.
