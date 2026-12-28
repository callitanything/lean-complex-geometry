module

public import ComplexGeometry.Surface.Contraction.Inverse
public import ComplexGeometry.Surface.Contraction.Canonical

/-!
# Blowing up the contracted point recovers the given surface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry
open RiemannSphere
open scoped RiemannSphere

open PointBlowup

namespace Contraction

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {i : RiemannSphere → X}
  {e : E ≃L[ℂ] ℂ × ℂ}
variable (D : Contraction e i)

variable [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X]


/-- The comparison over the quotient, including the prescribed parametrization
of the exceptional curve. -/
def blowupEquiv : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e D.centre where
  toFun := D.toBlowup
  invFun := D.fromBlowup
  left_inv := D.fromBlowup_toBlowup
  right_inv := D.toBlowup_fromBlowup
  contMDiff_toFun := D.holomorphic_toBlowup
  contMDiff_invFun := D.holomorphic_fromBlowup

@[simp] theorem blowdown_blowupEquiv (x : X) :
    blowdown e D.centre (D.blowupEquiv x) = D.project x := rfl

@[simp] theorem blowupEquiv_curve (z : RiemannSphere) :
    D.blowupEquiv (i z) = exceptional e D.centre z := D.toBlowup_curve z

@[simp] theorem blowupEquiv_symm_exceptional (z : RiemannSphere) :
    D.blowupEquiv.symm (exceptional e D.centre z) = i z :=
  D.blowupEquiv.symm_apply_eq.mpr (D.blowupEquiv_curve z).symm

theorem eq_blowupEquiv {f : X → PointBlowup e D.centre}
    (hc : Continuous f) (hf : ∀ x, blowdown e D.centre (f x) = D.project x) :
    f = D.blowupEquiv := by
  have he : IsClosed {x | f x = D.blowupEquiv x} := isClosed_eq hc D.blowupEquiv.continuous
  have hs : D.rep '' {D.centre}ᶜ ⊆ {x | f x = D.blowupEquiv x} := by
    rintro _ ⟨y,hy,rfl⟩
    have h₁ : (f (D.rep y)).base = y := (hf _).trans (D.project_rep y)
    have h₂ : (D.blowupEquiv (D.rep y)).base = y := D.project_rep y
    have hh : y ≠ D.centre := hy
    change f (D.rep y) = D.blowupEquiv (D.rep y)
    exact (PointReplacement.lift_base (h₁.trans_ne hh)).symm.trans
      ((congrArg PointReplacement.lift (h₁.trans h₂.symm)).trans
        (PointReplacement.lift_base (h₂.trans_ne hh)))
  exact funext fun x ↦ closure_minimal hs he (D.dense_image_rep x)

theorem existsUnique_blowupEquiv :
    ∃! f : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ PointBlowup e D.centre,
      ∀ x, blowdown e D.centre (f x) = D.project x :=
  ⟨D.blowupEquiv,D.blowdown_blowupEquiv,fun f hf ↦ Diffeomorph.ext
    (congrFun (D.eq_blowupEquiv f.continuous hf))⟩

end Contraction

end ComplexGeometry
