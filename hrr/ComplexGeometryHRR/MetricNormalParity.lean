module

public import ComplexGeometryHRR.MetricNormalInverse

@[expose] public section

/-! Normal coordinates read the comparison with the inverse tangent frame. -/
noncomputable section
namespace IndexInterop
open ANNS.ChapterIII ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ComplexGeometry.DolParityCoordinates ComplexGeometry.DolbeaultSymbol
open Matrix ExteriorAlgebra
open scoped Matrix TensorProduct ComplexOrder

variable {n r : ℕ}

def normalExterior (B : Mat n) (δ : ZMod 2)
    (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ) : exteriorPart n δ :=
  ⟨ExteriorAlgebra.map ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap.comp B⁻¹.mulVecLin) a.val,
    exteriorMap_evenOdd _ δ a.val a.property⟩

theorem metricExterior_one (a : ExteriorAlgebra ℂ (H n)) :
    metricExterior 1 a = antiExterior n
      (ExteriorAlgebra.map (EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap a) := by
  rw [← metricExterior_factor]
  congr 1
  congr 1
  ext u
  simp [metricDualEuclidean, metricDual]

theorem metricPointColumns_normal (G B : Mat n) (hG : G.PosDef) (hB : pull G B = 1)
    (δ : ZMod 2) (a : CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (H n)) δ) (c : Fin r → ℂ) :
    parityBack B (isUnit_of_pull_one hB) (metricPointColumns (r := r) G hG δ (a ⊗ₜ[ℂ] c)) =
      exteriorColumns n r δ (fun j ↦ c j • normalExterior B δ a) := by
  apply Subtype.ext
  change backColumns B (metricPointColumns (r := r) G hG δ (a ⊗ₜ[ℂ] c)).val = _
  rw [metricPointColumns_pure, metricColumns_normal_inverse G B hB]
  funext j
  rw [exteriorColumns_apply]
  change c j • metricExterior 1 (ExteriorAlgebra.map B⁻¹.mulVecLin a.val) =
    antiExterior n (c j • ExteriorAlgebra.map
      ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)).symm.toLinearMap.comp B⁻¹.mulVecLin) a.val)
  rw [map_smul, metricExterior_one, ← ExteriorAlgebra.map_comp_map]
  rfl
