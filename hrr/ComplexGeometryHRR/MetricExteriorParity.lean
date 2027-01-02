module

public import ComplexGeometryHRR.MetricExteriorDisplays
public import ComplexGeometry.Analysis.Dolbeault.ParityComparison
public import ComplexGeometry.Analysis.Dolbeault.ExteriorComparison

@[expose] public section

/-! Both parity spaces are preserved by the metric exterior comparison. -/
noncomputable section
namespace IndexInterop

open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolbeaultSymbol ExteriorAlgebra
open scoped ComplexConjugate

variable {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Exterior maps preserve the standard parity grading. -/
theorem exteriorMap_evenOdd (f : U →ₗ[ℂ] V) (b : ZMod 2) (x : ExteriorAlgebra ℂ U)
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ U) b) :
    ExteriorAlgebra.map f x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) b := by
  let F := ExteriorAlgebra.map f
  have hrange : (LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℂ U))).map
      F.toLinearMap ≤ LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℂ V)) := by
    rintro _ ⟨x, ⟨v, rfl⟩, rfl⟩
    exact ⟨f v, (ExteriorAlgebra.map_apply_ι f v).symm⟩
  have hparity : (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ U) b).map F.toLinearMap ≤
      CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ V) b := by
    simp only [CliffordAlgebra.evenOdd, Submodule.map_iSup, Submodule.map_pow]
    exact iSup_mono (fun q ↦ pow_le_pow_left hrange q.val)
  exact (Submodule.map_le_iff_le_comap.mp hparity) hx

variable {n r : ℕ}

def metricDualEuclidean (G : Mat n) : H n →ₗ[ℂ] Euclidean n :=
  (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap.comp (metricDual G)

theorem metricExterior_factor (G : Mat n) (x : ExteriorAlgebra ℂ (H n)) :
    antiExterior n (ExteriorAlgebra.map (metricDualEuclidean G) x) = metricExterior G x := by
  change ExteriorAlgebra.map (antiLetter n) (ExteriorAlgebra.map (metricDualEuclidean G) x) =
    ExteriorAlgebra.map (metricLetter G) x
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
  congr 1

theorem metricColumns_parity (G : Mat n) (b : ZMod 2) (x : ExteriorAlgebra ℂ (H n))
    (hx : x ∈ CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) b) (c : Fin r → ℂ) :
    metricColumns G x c ∈ paritySpace n r b := by
  apply (paritySpace_iff_components b _).mpr
  intro j
  refine ⟨c j • ExteriorAlgebra.map (metricDualEuclidean G) x,
    (CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Euclidean n)) b).smul_mem _
      (exteriorMap_evenOdd (metricDualEuclidean G) b x hx), ?_⟩
  change antiExterior n (c j • ExteriorAlgebra.map (metricDualEuclidean G) x) =
    c j • metricExterior G x
  rw [map_smul, metricExterior_factor]
