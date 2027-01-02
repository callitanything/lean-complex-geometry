module

public import ComplexGeometry.Surface.MinimalModel.Sequence.PointBlowdown
import ComplexGeometry.Surface.Blowup.Canonical.ExceptionalCurve
import ComplexGeometry.Surface.Contraction.Exceptional
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat

/-!
# A point blow-down contracts a genuine exceptional curve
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

theorem IsEmbeddedRationalCurve.comp_equiv {i : RiemannSphere → X}
    (C : IsEmbeddedRationalCurve E i) (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) :
    IsEmbeddedRationalCurve E (φ ∘ i) := by
  refine ⟨φ.contMDiff.comp C.holomorphic,φ.toHomeomorph.isEmbedding.comp C.embedding,?_⟩
  intro x
  rw [mfderiv_comp x ((φ.contMDiff _).mdifferentiableAt (by simp))
    ((C.holomorphic _).mdifferentiableAt (by simp))]
  rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (x := i x) φ (by simp)]
  exact (φ.mfderivToContinuousLinearEquiv (by simp) (i x)).injective.comp (C.immersion x)

variable [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ,E) ∞ Y]

theorem IsExceptionalCurveOfFirstKind.comp_equiv [FiniteDimensional ℂ E]
    {i : RiemannSphere → X} (C : IsExceptionalCurveOfFirstKind E i)
    (hd : Module.finrank ℂ E = 2) (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) :
    IsExceptionalCurveOfFirstKind E (φ ∘ i) :=
  (C.toIsEmbeddedRationalCurve.exceptional_iff_localDiffeomorph φ.isLocalDiffeomorph hd
    (C.toIsEmbeddedRationalCurve.comp_equiv φ)).mp C

variable [T2Space Y]

theorem IsPointBlowdown.exists_exceptional {p : X → Y} (hp : IsPointBlowdown E p) :
    ∃ (i : RiemannSphere → X) (a : Y), IsExceptionalCurveOfFirstKind E i ∧
      p ⁻¹' {a} = range i ∧ (∀ x y, p x = p y ↔ x = y ∨ x ∈ range i ∧ y ∈ range i) := by
  obtain ⟨e,a,φ,hφ⟩ := hp
  let := e.symm.toLinearEquiv.finiteDimensional
  let i := φ.symm ∘ exceptional e a
  have hi (x : X) : x ∈ range i ↔ φ x ∈ range (exceptional e a) := by
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z,(φ.apply_symm_apply _).symm⟩
    · rintro ⟨z,hz⟩
      exact ⟨z,φ.symm_apply_eq.mpr hz⟩
  refine ⟨i,a,(isExceptionalCurveOfFirstKind e a).comp_equiv (finrank_eq_two e) φ.symm,?_,?_⟩
  · ext x
    rw [hi x,range_exceptional,mem_preimage,mem_preimage,hφ]
  · intro x y
    rw [← hφ x,← hφ y,blowdown_eq_iff,hi x,hi y]
    exact or_congr φ.injective.eq_iff Iff.rfl

theorem IsPointBlowdown.not_minimal {p : X → Y} (hp : IsPointBlowdown E p) :
    ¬ IsMinimalSurface E X := by
  obtain ⟨i,_,C,_⟩ := hp.exists_exceptional
  exact fun h ↦ h.no_exceptional i C

end ComplexGeometry
