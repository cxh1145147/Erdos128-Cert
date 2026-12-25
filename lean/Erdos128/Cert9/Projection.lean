import Erdos128.Cert9.Catalogue

namespace Erdos128.Cert9
open Cert

variable {r k : Nat}

noncomputable def projected (m : Nat → Int) (i : Nat) :=
  ((List.range 9).map fun j => m (delIdx i j)).sum

end Erdos128.Cert9
