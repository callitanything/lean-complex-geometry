module

public import ComplexGeometry.Fibration.BaseChange.Root.RootBaseChange
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The power base change away from the central fibre
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace RootPresentation

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {f : M → ℂ} (D : RootPresentation E f)

theorem exists_puncturedHomeomorph [T2Space M] [IsManifold 𝓘(ℂ, E) ∞ M] :
    ∃ e : {r : D.Cover // D.parameter r ≠ 0} ≃ₜ
      {p : PowerBaseChange f D.multiplicity // p.val.2 ≠ 0},
      ∀ r, (e r).val = D.toBaseChange r.val := by
  let S : Set (PowerBaseChange f D.multiplicity) := {p | p.val.2 ≠ 0}
  let g := S.restrictPreimage D.toBaseChange
  have hg : IsProperMap g := D.isProperMap_toBaseChange.restrictPreimage S
  have hbij : Bijective g := by
    constructor
    · intro a b hab
      apply Subtype.ext
      apply D.injOn_toBaseChange a.property b.property
      exact congrArg Subtype.val hab
    · intro y
      obtain ⟨r, hr⟩ := D.surjective_toBaseChange y.val
      have hr' : D.parameter r ≠ 0 := by
        have he := congrArg (fun t : PowerBaseChange f D.multiplicity ↦ t.val.2) hr
        change D.parameter r = y.val.val.2 at he
        rw [he]
        exact y.property
      exact ⟨⟨r, hr'⟩, Subtype.ext hr⟩
  let e := (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨hg.continuous, hg.isClosedMap, hbij⟩).homeomorph g
  exact ⟨e, fun _ ↦ rfl⟩

end RootPresentation

end ComplexGeometry
