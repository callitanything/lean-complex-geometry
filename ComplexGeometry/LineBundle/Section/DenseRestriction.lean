module

public import ComplexGeometry.LineBundle.Section.Restriction
public import ComplexGeometry.Manifold.Function.Basic
import ComplexGeometry.LineBundle.Section.Identity
import ComplexGeometry.Manifold.Canonical.Section.PowerRestriction

/-!
# Injectivity of restriction to a dense open

In the line bundle case compare sections using local coefficients.
The scalar stored in the preferred frame need not be continuous.
-/

public section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {U V : Opens M}

theorem injective_holomorphicRestrict_of_dense (i : V ≤ U) (hd : Dense {x : U | x.val ∈ V}) :
    Injective (holomorphicRestrict (E := E) i) := by
  intro f g h
  apply DFunLike.coe_injective
  apply Continuous.ext_on hd f.contMDiff.continuous g.contMDiff.continuous
  intro x hx
  have hh := congrArg (fun q : HolomorphicFunction E V ↦ q ⟨x.val, hx⟩) h
  rw [holomorphicRestrict_apply, holomorphicRestrict_apply] at hh
  have he : Opens.inclusion i ⟨x.val, hx⟩ = x := Subtype.ext rfl
  simpa only [he] using hh

theorem LineCocycle.injective_restrictSections_of_dense (L : LineCocycle E M ι)
    (i : V ≤ U) (hd : Dense {x : U | x.val ∈ V}) :
    Injective (L.restrictSections i) := by
  intro s t h
  apply (L.restrict U).eq_of_dense hd
  intro x hx
  have hh := congrArg (fun q : L.sectionsOn V ↦ q.val ⟨x.val, hx⟩) h
  rw [LineCocycle.restrictSections_apply, LineCocycle.restrictSections_apply] at hh
  have he : Opens.inclusion i ⟨x.val, hx⟩ = x := Subtype.ext rfl
  simpa only [he] using hh

end ComplexGeometry
