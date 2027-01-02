module

public import ComplexGeometryHRR.ChernNumber
public import ComplexGeometryHRR.EulerComparison
public import ComplexGeometryHRR.FundamentalComparison
public import ComplexGeometry.Manifold.Topology.ComplexDuality

public section

/-!
# The integral on a compact complex manifold

The integral of Hirzebruch–Riemann–Roch is written in coordinates of the model space. It is the
evaluation on the fundamental class of the complex orientation up to a sign that depends only on
the dimension, so it does not depend on the coordinates.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger CategoryTheory Module TauCeti
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.DolbeaultRealAtlas
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The real coordinates with consecutive real and imaginary parts. -/
@[expose] def realCoordinates : E ≃L[ℝ] EuclideanSpace ℝ (Fin (n * 2)) :=
  (e.restrictScalars' ℝ).trans (toComplex n).symm

variable {E} in
theorem realCoordinates_apply (v : E) : realCoordinates E e v = (toComplex n).symm (e v) := by
  rw [realCoordinates, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_restrictScalars']

variable {E} in
theorem realCoordinates_symm_apply (w : EuclideanSpace ℝ (Fin (n * 2))) :
    (realCoordinates E e).symm w = e.symm (toComplex n w) := by
  apply (realCoordinates E e).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, realCoordinates_apply,
    ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]

variable [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

variable {E} in
/-- The charts used for the integral are the given charts in the real coordinates. -/
theorem coord_pure (x : X) : coord (pure E X e) x =
    (chartAt E x).transHomeomorph (realCoordinates E e).toHomeomorph := by
  refine OpenPartialHomeomorph.ext _ _ (fun y ↦ ?_) (fun w ↦ ?_) ?_
  · exact (realCoordinates_apply e _).symm
  · exact congrArg (chartAt E x).symm (realCoordinates_symm_apply e w).symm
  rw [DolbeaultRealAtlas.source]
  rfl

variable {E} in
/-- The real coordinates carry the complex orientation to the standard orientation. -/
theorem map_realCoordinates (d : finrank ℂ E = n) :
    Orientation.map (Fin (n * 2)) (realCoordinates E e).toLinearEquiv
      (Orientation.reindex ℝ E (finCongr (by rw [d, mul_comm])) (complexOrientation E)) =
        (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis.orientation := by
  let c : Basis (Fin n) ℂ E := (Pi.basisFun ℂ (Fin n)).map e.symm.toLinearEquiv
  have hc := complexBasisRealification_orientation c d.symm
  have hr : Orientation.reindex ℝ E (finCongr (by rw [d, mul_comm])) (complexOrientation E) =
      ((complexBasisRealification c).reindex (finCongr (Nat.mul_comm 2 n))).orientation := by
    rw [Basis.orientation_reindex, hc, Orientation.reindex_finCongr_reindex_finCongr]
  rw [hr, ← Basis.orientation_map]
  congr 1
  refine Basis.eq_of_apply_eq fun j ↦ ?_
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  have hj : (finCongr (Nat.mul_comm 2 n)).symm (finProdFinEquiv (i, k)) =
      (finProdFinEquiv.trans (finCongr (Nat.mul_comm n 2))) (i, k) := rfl
  have hv : (complexBasisRealification c).reindex (finCongr (Nat.mul_comm 2 n))
      (finProdFinEquiv (i, k)) = Complex.basisOneI k • c i := by
    rw [Basis.reindex_apply, hj, complexBasisRealification, Basis.reindex_apply,
      Equiv.symm_apply_apply, Basis.smulTower'_apply]
  rw [Basis.map_apply, hv]
  apply (toComplex n).injective
  have hL (v : E) : toComplex n ((realCoordinates E e).toLinearEquiv v) = e v :=
    (congrArg (toComplex n) (realCoordinates_apply e v)).trans
      ((toComplex n).apply_symm_apply _)
  have hci : e (c i) = Pi.basisFun ℂ (Fin n) i := e.apply_symm_apply _
  have hb : (EuclideanSpace.basisFun (Fin (n * 2)) ℝ).toBasis (finProdFinEquiv (i, k)) =
      axis n (finProdFinEquiv (i, k)) := by
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  rw [hL, hb]
  have hs : e (Complex.basisOneI k • c i) = Complex.basisOneI k • Pi.basisFun ℂ (Fin n) i :=
    (e.map_smul _ _).trans (congrArg (_ • ·) hci)
  rw [hs, Pi.basisFun_apply]
  fin_cases k
  · refine Eq.trans ?_ (toComplex_axis_real i).symm
    simp [ANNS.ChapterIII.OneOne.e]
  · refine Eq.trans ?_ (toComplex_axis_imag i).symm
    simp [ANNS.ChapterIII.OneOne.e]

/-- Changing the degree and changing it back does nothing. -/
theorem ordinaryDegree_symm {Y : Type} [TopologicalSpace Y] {p q : ℕ} (h : p = q) (h' : q = p)
    (a : singularCohomology ℚ Y p) : ordinaryDegree h' (ordinaryDegree h a) = a := by
  subst h
  rfl

variable {r : ℕ} [T2Space X] [CompactSpace X]

variable {E} in
/-- The integral is the evaluation on the fundamental class of the complex orientation, up to a
sign that depends only on the dimension. The class can be computed in any model `F` whose charts
differ from the given ones by a linear equivalence. -/
theorem evenIntegral_eq_pairing_of_model {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X] (f : E ≃L[ℂ] F)
    (hf : ∀ x : X, chartAt F x = (chartAt E x).transHomeomorph f.toHomeomorph)
    (e : E ≃L[ℂ] (Fin (r + 1) → ℂ)) (d : finrank ℂ F = r + 1)
    (a : singularCohomology ℚ X (2 * (r + 1))) :
    evenIntegralInCoordinates E X e (singularEvenCohomologyOf ℚ X (r + 1) a) =
      (orientationSign (2 * r + 1) : ℚ) * pairing ℚ (2 * r + 2) a
        (singularHomologyRationalization X (2 * r + 2)
          ((complexFundamentalOrientation (E := F) X (r := r) d).fundamentalClass
            (real_dimension_of_complex (r := r) d))) := by
  let b := pure E X e
  let := charted b
  let := smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin ((r + 1) * 2))) X
  have hK : (r + 1) * 2 = 2 * r + 2 := by ring
  let e' : F ≃L[ℂ] (Fin (r + 1) → ℂ) := f.symm.trans e
  have hφ (x : X) : coord b x =
      (chartAt F x).transHomeomorph (realCoordinates F e').toHomeomorph := by
    rw [coord_pure e X x, hf x]
    refine OpenPartialHomeomorph.ext _ _ (fun y ↦ ?_) (fun w ↦ ?_) rfl
    · change realCoordinates E e _ = realCoordinates F e' (f _)
      rw [realCoordinates_apply, realCoordinates_apply]
      exact congrArg (fun v ↦ (toComplex (r + 1)).symm (e v)) (f.symm_apply_apply _).symm
    · change (chartAt E x).symm ((realCoordinates E e).symm w) =
        (chartAt E x).symm (f.symm ((realCoordinates F e').symm w))
      rw [realCoordinates_symm_apply, realCoordinates_symm_apply]
      exact congrArg (chartAt E x).symm (f.symm_apply_apply _).symm
  have h := integral_eq_orientationSign d hK (interleavedOrientation b) (coord b) (mem b)
    (fun x ↦ interleaved_orientation_chart b x x (mem b x)) (realCoordinates F e') hφ
    (map_realCoordinates e' d) (ordinaryDegree (Nat.mul_comm (r + 1) 2).symm a)
  have hd : ordinaryDegree hK (ordinaryDegree (Nat.mul_comm (r + 1) 2).symm a) = a :=
    ordinaryDegree_symm _ _ a
  rw [hd] at h
  refine Eq.trans ?_ h
  unfold evenIntegralInCoordinates
  simp only [LinearMap.comp_apply, singularEvenCohomologyComponent_of]

variable {E} in
/-- The integral as an evaluation on the fundamental class, in the given charts. -/
theorem evenIntegral_eq_pairing (e : E ≃L[ℂ] (Fin (r + 1) → ℂ)) (d : finrank ℂ E = r + 1)
    (a : singularCohomology ℚ X (2 * (r + 1))) :
    evenIntegralInCoordinates E X e (singularEvenCohomologyOf ℚ X (r + 1) a) =
      (orientationSign (2 * r + 1) : ℚ) * pairing ℚ (2 * r + 2) a
        (singularHomologyRationalization X (2 * r + 2)
          ((complexFundamentalOrientation X (r := r) d).fundamentalClass
            (real_dimension_of_complex (r := r) d))) :=
  evenIntegral_eq_pairing_of_model X (.refl ℂ E) (fun _ ↦
    (OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl)) e d a

/-- The integral does not depend on the coordinates of the model space. -/
theorem evenIntegral_eq_of_coordinates (e e' : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegralInCoordinates E X e = evenIntegralInCoordinates E X e' := by
  cases n with
  | zero => rw [show e = e' from ContinuousLinearEquiv.ext (funext fun _ ↦ Subsingleton.elim _ _)]
  | succ r =>
    have d : finrank ℂ E = r + 1 := e.toLinearEquiv.finrank_eq.trans (by simp)
    refine LinearMap.ext fun a ↦ ?_
    have h (f : E ≃L[ℂ] (Fin (r + 1) → ℂ)) : evenIntegralInCoordinates E X f a =
        evenIntegralInCoordinates E X f (singularEvenCohomologyOf ℚ X (r + 1)
          (singularEvenCohomologyComponent ℚ X (r + 1) a)) := by
      unfold evenIntegralInCoordinates
      simp only [LinearMap.comp_apply, singularEvenCohomologyComponent_of]
    rw [h e, h e', evenIntegral_eq_pairing X e d, evenIntegral_eq_pairing X e' d]

/-- The integral computed in any model coordinates equals the ordinary integral. -/
theorem evenIntegral_eq_inCoordinates (e : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegral E X = evenIntegralInCoordinates E X e := by
  have hn : finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (by simp)
  subst n
  exact evenIntegral_eq_of_coordinates E X (modelCoordinates E) e

end IndexInterop
