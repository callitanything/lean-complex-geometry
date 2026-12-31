module

public import ComplexGeometry.Surface.Contraction.Descent.MappingProperty
public import ComplexGeometry.Surface.Contraction.Exceptional

/-!
# A single point blow-down up to biholomorphism
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace E Y]

theorem PointBlowup.blowdown_eq_iff (e : E ≃L[ℂ] ℂ × ℂ) (a : Y) (p q : PointBlowup e a) :
    blowdown e a p = blowdown e a q ↔
      p = q ∨ (p ∈ range (exceptional e a) ∧ q ∈ range (exceptional e a)) := by
  rw [range_exceptional]
  constructor
  · intro h
    by_cases hp : p.base = a
    · exact Or.inr ⟨hp,h.symm.trans hp⟩
    · exact Or.inl ((PointReplacement.lift_base hp).symm.trans
        ((congrArg PointReplacement.lift h).trans
          (PointReplacement.lift_base (h.symm.trans_ne hp))))
  · rintro (rfl | ⟨hp,hq⟩)
    · rfl
    · exact (show p.base = a from hp).trans (show q.base = a from hq).symm

variable [T2Space Y]

/-- A map identified over the target with the projection from an actual
point blow-up. The point and the linear coordinates are existential. -/
def IsPointBlowdown (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    {X Y : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y]
    [ChartedSpace E Y] [T2Space Y] (p : X → Y) : Prop :=
  ∃ (e : E ≃L[ℂ] ℂ × ℂ) (a : Y) (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e a),
    ∀ x, blowdown e a (φ x) = p x

theorem PointBlowup.isPointBlowdown (e : E ≃L[ℂ] ℂ × ℂ) (a : Y) :
    IsPointBlowdown E (blowdown e a) :=
  ⟨e,a,Diffeomorph.refl _ _ _,fun _ ↦ rfl⟩

theorem Contraction.isPointBlowdown [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]
    {e : E ≃L[ℂ] ℂ × ℂ} {i : RiemannSphere → X} (D : Contraction e i) :
    IsPointBlowdown E D.project :=
  ⟨e,D.center,D.blowupEquiv,D.blowdown_blowupEquiv⟩

variable [IsManifold 𝓘(ℂ,E) ∞ Y]

theorem IsPointBlowdown.isModificationOffFinite {p : X → Y} (hp : IsPointBlowdown E p) :
    IsModificationOffFinite E p := by
  obtain ⟨e,a,φ,hφ⟩ := hp
  rw [← show blowdown e a ∘ φ = p from funext hφ]
  exact (PointBlowup.isModificationOffFinite e a).comp (.of_equiv φ)

theorem PointBlowup.existsUnique_contractionEquiv (e : E ≃L[ℂ] ℂ × ℂ) (a : Y)
    {e' : E ≃L[ℂ] ℂ × ℂ} (D : Contraction e' (exceptional e a)) :
    ∃! φ : D.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y, ∀ p, φ (D.project p) = blowdown e a p := by
  let := e.symm.toLinearEquiv.finiteDimensional
  apply D.isModificationOffFinite.existsUnique_equiv (PointBlowup.isModificationOffFinite e a)
  intro p q
  rw [D.project_eq_project,blowdown_eq_iff]

end ComplexGeometry
