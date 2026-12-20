module

public import Lean.Data.Options

@[expose] public section

/-! The options the surface printer reads. An option is registered by its
initializer, which a module runs only for an import that loads this module's
code at compile time. `RePPL.Ch.Surface.Print` imports this module as `meta`,
so every module that can print a Church program registers them, with or without
a `meta` import of its own. -/

set_option autoImplicit false

namespace RePPL.Ch.Surface

namespace Print.Options

/-- Print the program a Church call inlines, instead of the call itself. -/
register_option pp.church.inline : Bool := {
  defValue := false
  descr := "print the program a Church call inlines instead of `name a₁ … aₙ`"
}

register_option pp.church.notation : Bool := {
  defValue := true
  descr := "contract Church programs to mathematical surface notation"
}

end Print.Options

end RePPL.Ch.Surface
