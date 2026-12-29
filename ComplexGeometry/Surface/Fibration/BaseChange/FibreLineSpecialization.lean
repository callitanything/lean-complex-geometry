module

public import ComplexGeometry.Surface.Fibration.BaseChange.FibreLineBoundary

/-!
# The injective map from the specialization of a higher direct image
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Module LineCocycle holomorphicGerms
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fibreDivisorSection hp b).val x ≠ 0})

local notation "s" => fibreDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

/-- The base change homomorphism to cohomology on the whole Cartier fibre. -/
def fibreLineBaseChange (q : ℕ) :
    moduleFibre (R q) b →ₗ[ℂ] moduleCohomology (divisorModule s K) q :=
  (moduleFibreKernel (R q) b).liftQ (fibreLineRestriction hp b K q)
    (ker_fibreLineRestriction hp b K hd q).ge

theorem fibreLineBaseChange_apply (q : ℕ) (v : moduleStalk (R q) b) :
    fibreLineBaseChange hp b K hd q (moduleFibreMap _ b v) =
      fibreLineRestriction hp b K q v := rfl

theorem injective_fibreLineBaseChange (q : ℕ) :
    Injective (fibreLineBaseChange hp b K hd q) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  obtain ⟨w,rfl⟩ := (moduleFibreKernel (R q) b).mkQ_surjective v
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  rw [← ker_fibreLineRestriction hp b K hd q]
  exact hv

theorem exact_fibreLineBaseChange_boundary (q : ℕ) :
    Function.Exact (fibreLineBaseChange hp b K hd q) (fibreLineBoundary hp b K hd q) := by
  intro v
  rw [exact_fibreLineRestriction_boundary hp b K hd q v]
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨moduleFibreMap _ b u,hu⟩
  · rintro ⟨u,hu⟩
    obtain ⟨w,rfl⟩ := (moduleFibreKernel (R q) b).mkQ_surjective u
    exact ⟨w,hu⟩

end ComplexGeometry
