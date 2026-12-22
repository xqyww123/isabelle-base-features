# type_parameter_shadowing

An explicit type parameter of `type_synonym`, `datatype` or `codatatype` can have the same name as a
fixed type variable in the surrounding context. Inside the declaration the parameter stands for a new
type variable, with no sort constraint inherited from its namesake.

```isabelle
context fixes x :: "'a::order" begin

type_synonym 'a relation = "('a × 'a) set"
datatype 'a box = Box 'a

term "x :: 'a"
end
```

The declaration of `box` means the same as `datatype 'b box = Box 'b` with a fresh `'b`.
The last line still refers to the original ordered type. An outer type variable does not become
an implicit parameter: `datatype box = Box 'a` is still rejected.

The scope includes the whole mutually recursive group and the type annotations in selector default
equations. Terms fixed outside the declaration keep their original types. The feature changes the
commands and their ML text readers, not the interfaces taking already constructed types and terms.

## ML

`Typedecl.shadow_type_parameters ctxt params body` takes the parameter names of the declaration
and a function returning its type and term inputs. It returns a renaming for the explicit parameters
and a context operation for reading the body. Use the same pair for the whole declaration. Apply the
context operation only to reader calls, not to the local theory being extended. `body` is not called
when no parameter shadows a fixed variable.

A translation that introduces its own internal type variable independently of the input must reserve
its name in the context first, for example with `Variable.declare_names`.

Type text that a translation reads in the context it is given belongs to the declaration, so a
parameter is renamed there too. To keep a stored type independent of the declaration, read it
beforehand, for example when the translation is installed.

## Tests

Build `Type_Parameter_Shadowing_Test` with `-d tests` using the patched Isabelle.

## Sources

The Isabelle sources of a released version are the tag of
[isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/type_parameter_shadowing/<m>`, where `<m>` is the last number of the package
version. For example, version `2026.0.1` corresponds to `Isabelle2026/type_parameter_shadowing/1`.
