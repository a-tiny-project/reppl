import RePPL.Ch.Provenance

/-! The simp set of the law side's kernel readings. -/

namespace RePPL.Ag.Continuous

/-- The readings of a first-order interpretation's kernel at each constructor,
the law side's counterpart of `church_semantics`. It is a separate set because
`church_semantics` rewrites the goals `derive` already answers through the
kernel interpretation, and a reading added there could change how one of them
is answered. `derive` uses this set only on a residual equation that names a
first-order interpretation's kernel and that `church_semantics` leaves open.
No reading is in both sets. -/
register_simp_attr church_law

initialize RePPL.Ch.Provenance.recordAttribute `church_law

end RePPL.Ag.Continuous
