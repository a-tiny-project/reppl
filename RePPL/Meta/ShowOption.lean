module

public import Lean.Data.Options

@[expose] public section

/-! The option `#show` and `request` read. A module that defines either
imports this module as `meta`, so every module that can run one registers it. -/

set_option autoImplicit false

namespace RePPL.Graphics

register_option reppl.show.write : Bool := {
  defValue := false
  descr := "whether a file writes what a page draws beside itself: the SVG and view of a \
    `#show`, and the answer of a `request`. When false `#show` still renders the figure, so \
    a figure that cannot be drawn is still an error, and nothing is written. A page run sets \
    this to true."
}

end RePPL.Graphics
