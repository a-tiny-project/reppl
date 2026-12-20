module

public import RePPL.Ch.Data.RadixKey
public import RePPL.Ch.Surface.Notation
public meta import RePPL.Ch.Surface.Notation

@[expose] public section

set_option autoImplicit false

namespace RePPL.Ch.Data

open RePPL.Ch.Syntax.Core RePPL.Ch.Syntax.Type

def radixKey {key : Ty} (encoding : RadixKey.KeyEncoding key) : Val [key] (.list .bool) :=
  ch% value ⊢ encoding.encode value

def radixLookup? {τ : Ty} : Val [.list .bool, RadixMap τ] (.sum .unit τ) :=
  ch% tree, bits ⊢ RadixMap.lookup? tree bits

def radixLookupD {τ : Ty} : Val [.list .bool, RadixMap τ, τ] τ :=
  ch% fallback, tree, bits ⊢ RadixMap.lookupD fallback tree bits

def radixInsert {τ : Ty} : Val [τ, .list .bool, RadixMap τ] (RadixMap τ) :=
  ch% tree, bits, item ⊢ RadixMap.insert tree bits item

def radixErase {τ : Ty} : Val [.list .bool, RadixMap τ] (RadixMap τ) :=
  ch% tree, bits ⊢ RadixMap.erase tree bits

def radixModify {τ : Ty} : Val [.arrow τ τ, .list .bool, RadixMap τ] (RadixMap τ) :=
  ch% tree, bits, step ⊢ RadixMap.modify tree bits (fun old => step old)

def radixGetAndUpdate {τ : Ty} :
    Val [.arrow τ τ, .list .bool, RadixMap τ, τ] (.product τ (RadixMap τ)) :=
  ch% fallback, tree, bits, step ⊢
    RadixMap.getAndUpdate fallback tree bits (fun old => step old)

end RePPL.Ch.Data
