import Erdos128.Cert.Classification
import Erdos128.Cert.Reps

namespace Erdos128.Cert

theorem cover0 : Covers 0 cat0 := by
  intro _ _
  exact ⟨⟨0, by decide⟩, .refl _, fun i => Fin.elim0 i⟩

theorem cover1 : Covers 1 cat1 := step (by decide) cover0 wit0 extensions0
theorem cover2 : Covers 2 cat2 := step (by decide) cover1 wit1 extensions1
theorem cover3 : Covers 3 cat3 := step (by decide) cover2 wit2 extensions2
theorem cover4 : Covers 4 cat4 := step (by decide) cover3 wit3 extensions3
theorem cover5 : Covers 5 cat5 := step (by decide) cover4 wit4 extensions4
theorem cover6 : Covers 6 cat6 := step (by decide) cover5 wit5 extensions5
theorem cover7 : Covers 7 cat7 := step (by decide) cover6 wit6 extensions6
theorem cover8 : Covers 8 cat8 := step (by decide) cover7 wit7 extensions7

end Erdos128.Cert
