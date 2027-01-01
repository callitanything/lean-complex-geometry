module

public import ComplexGeometry.Sheaf.Duality.TopTrace
public import ComplexGeometry.Manifold.Hermitian.DolbeaultCoordinates

/-!
# Coordinates for the top-form trace

These formulas compare the ordinary trace and integral with scalar forms in arbitrary linear
coordinates. The coordinate-dependent expressions are retained for calculations in a chosen atlas.
-/

public noncomputable section

open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.FormComparison
open ANNS ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation TopologicalSpace CategoryTheory
open scoped Manifold ContDiff Topology

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry.SerreDuality

variable (E M : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- In any model coordinates, the top-form trace of a Dolbeault class is the integral trace for
any Hermitian metric on the induced atlas. -/
theorem topTrace_dolbeault (e : E ≃L[ℂ] (Fin n → ℂ))
    (g : Fundamental.Metric (pure E M e))
    (w : Dolbeault.Dol (Line.trivial (coordinateAtlas E M e)).data n n) :
    topTrace E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ))
      (scalarDolbeaultEquiv E M e n n w) = dolbeaultTrace g w := by
  calc
    topTrace E M (e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ))
      (scalarDolbeaultEquiv E M e n n w) =
        canonicalTrace E M e (moduleCohomologyMap n
          (HolomorphicForm.topIso M (coordinateBasis e)).hom (scalarDolbeaultEquiv E M e n n w)) :=
      topTrace_eq_canonicalTrace E M e _
    _ = canonicalTrace E M e (canonicalDolbeaultEquiv E M e n w) :=
      congrArg (canonicalTrace E M e) (scalarDolbeaultEquiv_top E M e n w)
    _ = dolbeaultTrace g w := canonicalTrace_dolbeault E M e g w

private theorem typedTopClass_coordinates (d : Module.finrank ℂ E = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (φ : typedForms E M n n) :
    typedDolbeaultClass E M n n (toTopCycle E M d φ) =
      scalarDolbeaultEquiv E M e n n (dolbeaultClass
        (topForm (pure E M e) ((formEquiv e n n).symm φ))) := by
  apply typedDolbeaultClass_eq_of_coordinates e
  exact (formEquiv e n n).apply_symm_apply φ

private theorem topTrace_dolbeault_with_dimension (d : Module.finrank ℂ E = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (g : Fundamental.Metric (pure E M e))
    (w : Dolbeault.Dol (Line.trivial (coordinateAtlas E M e)).data n n) :
    topTrace E M d (scalarDolbeaultEquiv E M e n n w) = dolbeaultTrace g w := by
  have ht := topTrace_dolbeault E M e g w
  have hd : e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ) = d := Subsingleton.elim _ _
  rw [hd] at ht
  exact ht

private theorem integralTopForm_eq_dolbeault (d : Module.finrank ℂ E = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (g : Fundamental.Metric (pure E M e))
    (φ : typedForms E M n n) :
    integralTopForm E M d φ = dolbeaultTrace g
      (dolbeaultClass (topForm (pure E M e) ((formEquiv e n n).symm φ))) := by
  have hval : (toTopCycle E M d φ).val = φ := rfl
  have ht := (topTrace_typedDolbeaultClass E M d (toTopCycle E M d φ)).symm
  rw [hval] at ht
  exact ht.trans ((congrArg (topTrace E M d) (typedTopClass_coordinates E M d e φ)).trans
    (topTrace_dolbeault_with_dimension E M d e g _))

omit [T2Space M] in
/-- The integral of a top-degree scalar form in chosen model coordinates and for a chosen
Hermitian metric, with the Borel measurable structure supplied internally. -/
def scalarFormIntegral (e : E ≃L[ℂ] (Fin n → ℂ))
    (g : Fundamental.Metric (pure E M e)) (v : (trivialData E M e).Form ⊤ n n) : ℂ :=
  let _ := borel M
  let _ : BorelSpace M := ⟨rfl⟩
  (ScalarForm.multiply (coordinateAtlas E M e)).integrate g v
    (ScalarForm.unitForm (coordinateAtlas E M e) ⊤)

/-- The ordinary top-form integral is computed by the scalar form in any model coordinates and
for any Hermitian metric on the induced atlas. -/
theorem integralTopForm_eq_coordinates (d : Module.finrank ℂ E = n)
    (e : E ≃L[ℂ] (Fin n → ℂ)) (g : Fundamental.Metric (pure E M e))
    (φ : typedForms E M n n) :
    integralTopForm E M d φ = scalarFormIntegral E M e g ((formEquiv e n n).symm φ) :=
  integralTopForm_eq_dolbeault E M d e g φ

end ComplexGeometry.SerreDuality
