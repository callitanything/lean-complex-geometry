module

public import ComplexGeometry.Analysis.HalfPlane.UpperDisc

/-!
# Period ratios in the upper half plane
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

namespace UpperDisc

theorem q_eq_iff_of_im_pos {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    q z = q w ↔ ∃ n : ℤ, w = n + z := by
  simpa only [Subtype.ext_iff, proj, add_comm] using
    (proj_eq_iff (⟨z, hz⟩ : upper) (⟨w, hw⟩ : upper))

theorem eventually_eq_of_q_eq {X : Type*} [TopologicalSpace X] {f : X → ℂ} {x : X}
    (hf : ContinuousAt f x) (hp : 0 < (f x).im)
    (he : ∀ᶠ y in 𝓝 x, q (f y) = q (f x)) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  let z : upper := ⟨f x, hp⟩
  obtain ⟨T, hT, hz, hinj⟩ := covering.isLocalHomeomorph.isLocallyInjective z
  have hS : IsOpen (Subtype.val '' T : Set ℂ) := upper.isOpen.isOpenMap_subtypeVal T hT
  have hfx : f x ∈ (Subtype.val '' T : Set ℂ) := ⟨z, hz, rfl⟩
  filter_upwards [hf (hS.mem_nhds hfx), he] with y hy hq
  obtain ⟨v, hv, hv'⟩ := hy
  have hh : proj v = proj z := Subtype.ext (by simpa [proj, hv'] using hq)
  exact hv'.symm.trans (congrArg Subtype.val (hinj hv hz hh))

end UpperDisc

end ComplexGeometry
