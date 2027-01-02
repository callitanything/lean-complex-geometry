module

public import ComplexGeometry.Sheaf.Module.RationalExtension.Sections

/-!
# Restriction and locality of triangular sections
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.RationalExtension

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

/-- A restriction uses the same preferred index at every point. -/
def restrictSections (h : U ≤ V) : T.sections E V →ₗ[ℂ] T.sections E U where
  toFun s := ⟨s.val ∘ Opens.inclusion h, by
    intro p
    have hm := contMDiff_inclusion (I := 𝓘(ℂ,E)) (n := ∞) h p
    exact ⟨(s.property (Opens.inclusion h p)).1.comp p hm, fun i hi ↦
      ((s.property (Opens.inclusion h p)).2 i hi).comp p hm⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem mem_sections_of_locally {s : V → ℂ × ℂ}
    (h : ∀ p : V, ∃ (U : Opens X) (_ : p.val ∈ U) (e : U ≤ V),
      s ∘ Opens.inclusion e ∈ T.sections E U) : s ∈ T.sections E V := by
  intro p
  obtain ⟨U,hp,e,hs⟩ := h p
  let q : U := ⟨p.val,hp⟩
  have ht (f : V → ℂ) : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f p ↔
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (f ∘ Opens.inclusion e) q :=
    (contDiffWithinAt_localInvariantProp (I := 𝓘(ℂ,E)) (I' := 𝓘(ℂ)) ∞).liftPropAt_iff_comp_inclusion e f q
  exact ⟨(ht _).mpr (hs q).1, fun i hi ↦ (ht _).mpr ((hs q).2 i hi)⟩

end ComplexGeometry.RationalExtension
