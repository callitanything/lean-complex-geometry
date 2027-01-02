module

public import ComplexGeometry.Topology.Betti.Euler
public import ComplexGeometry.Manifold.Chart.RechartEquiv
public import ComplexGeometry.Manifold.Topology.ComplexEulerNumber
public import ComplexGeometry.Sheaf.HolomorphicDeRham.ZeroDimensional
public import ComplexGeometryHRR.AbsoluteTransport
public import ComplexGeometryHRR.IntegralComparison
public import ComplexGeometryHRR.TangentChange
public import ComplexGeometryHRR.TopChernEuler
import ComplexGeometry.Manifold.Topology.LocalIndex.ChangeModel

public section

/-!
# The top Chern number is the Euler characteristic

For a compact complex manifold `X` of dimension `n` the integral of `cₙ(T_X)` is the
topological Euler characteristic. The top Chern class is the Euler class of the tangent bundle.
Its evaluation on the fundamental class is known for real manifolds. The index library and TauCeti
normalize the Euler class and the fundamental class with generators that may differ by a sign. The
sign occurs twice and cancels. Dimension zero is treated by Riemann–Roch.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory Module TauCeti
open ComplexGeometry ComplexGeometry.ANNSComparison ComplexGeometry.Singular
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold TauCeti.ComplexManifold

section Coordinates

variable {X : Type} [TopologicalSpace X]
  {H₁ H₂ : Type} [NormedAddCommGroup H₁] [NormedSpace ℂ H₁] [FiniteDimensional ℂ H₁]
  [NormedAddCommGroup H₂] [NormedSpace ℂ H₂] [FiniteDimensional ℂ H₂]
  [ChartedSpace H₁ X] [IsManifold 𝓘(ℂ, H₁) 1 X] [ChartedSpace H₂ X] [IsManifold 𝓘(ℂ, H₂) 1 X]
  (f : H₁ ≃L[ℂ] H₂)
  (hf : ∀ x : X, chartAt H₂ x = (chartAt H₁ x).transHomeomorph f.toHomeomorph)

local instance tangentNorm (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H] [ChartedSpace H X]
    (x : X) : NormedAddCommGroup (TangentSpace 𝓘(ℂ, H) x) := inferInstanceAs (NormedAddCommGroup H)
local instance tangentNormedSpace (H : Type) [NormedAddCommGroup H] [NormedSpace ℂ H]
    [ChartedSpace H X] (x : X) : NormedSpace ℂ (TangentSpace 𝓘(ℂ, H) x) :=
  inferInstanceAs (NormedSpace ℂ H)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
include hf in
/-- Linearly related charts give isomorphic tangent bundles. -/
private theorem nonempty_tangentIso :
    letI := modelTopology H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
    letI := modelTopology H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
    Nonempty (AtiyahSinger.ComplexBundle.Iso (TangentSpace 𝓘(ℂ, H₁) : X → Type)
      (TangentSpace 𝓘(ℂ, H₂) : X → Type)) := by
  let := modelTopology H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
  let := modelTopology H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
  let := isFiniteRank_model H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
  let := isFiniteRank_model H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
  let h : AtiyahSinger.ComplexBundle.Hom (TangentSpace 𝓘(ℂ, H₁) : X → Type)
      (TangentSpace 𝓘(ℂ, H₂) : X → Type) :=
    ⟨fun _ ↦ f.toLinearEquiv.toLinearMap, continuous_induced_rng.mpr
      ((continuous_tangentChange f hf).comp (g := fun z : TangentBundle 𝓘(ℂ, H₁) X ↦
        (⟨z.proj, f z.snd⟩ : TangentBundle 𝓘(ℂ, H₂) X))
          (continuous_unitTotalEquiv H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)))⟩
  exact ⟨h.toIso fun _ ↦ f.bijective⟩

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
include hf in
/-- The Chern classes of the tangent bundle agree for linearly related charts. -/
theorem evenChern_tangent_eq [T2Space X] [CompactSpace X]
    (h₁ : letI := modelTopology H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
      ContinuousHermitianMetric (TangentSpace 𝓘(ℂ, H₁) : X → Type))
    (h₂ : letI := modelTopology H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
      ContinuousHermitianMetric (TangentSpace 𝓘(ℂ, H₂) : X → Type)) (k : ℕ) :
    letI := modelTopology H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
    letI := modelTopology H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
    letI := isFiniteRank_model H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
    letI := isFiniteRank_model H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
    evenChern (TangentSpace 𝓘(ℂ, H₁) : X → Type) h₁ k =
      evenChern (TangentSpace 𝓘(ℂ, H₂) : X → Type) h₂ k := by
  let := modelTopology H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
  let := modelTopology H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
  let := isFiniteRank_model H₁ (TangentSpace 𝓘(ℂ, H₁) : X → Type)
  let := isFiniteRank_model H₂ (TangentSpace 𝓘(ℂ, H₂) : X → Type)
  obtain ⟨i⟩ := nonempty_tangentIso f hf
  exact congrArg (fun c ↦ singularEvenCohomologyOf ℚ X k
    (singularCohomologyRationalization X (2 * k) c)) (globalChernClass_eq_of_iso _ h₁ _ h₂ i k)

end Coordinates

attribute [local instance] holTangentNorm holTangentNormedSpace

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {n : ℕ}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The Chern classes of the tangent bundle do not depend on the coordinates of the model. -/
theorem tangentChern_eq_of_coordinates (e e' : E ≃L[ℂ] (Fin n → ℂ)) (k : ℕ) :
    tangentChernInCoordinates E X e k = tangentChernInCoordinates E X e' k := by
  let b := pure E X e
  let b' := pure E X e'
  exact @evenChern_tangent_eq X _ (H n) (H n) _ _ _ _ _ _ b.charted (b.complex 1) b'.charted
    (b'.complex 1) (e.symm.trans e') (fun x ↦
      (transHomeomorph_symm_trans (chartAt E x) e e').symm) _ _
    (tangentHermitian b (Tangent.Hermitian.choose b))
    (tangentHermitian b' (Tangent.Hermitian.choose b')) k

/-- The tangent Chern class computed in any model coordinates equals the ordinary class. -/
theorem tangentChern_eq_inCoordinates (e : E ≃L[ℂ] (Fin n → ℂ)) (k : ℕ) :
    tangentChern E X k = tangentChernInCoordinates E X e k := by
  have hn : finrank ℂ E = n := e.toLinearEquiv.finrank_eq.trans (by simp)
  subst n
  exact tangentChern_eq_of_coordinates E X (modelCoordinates E) e k

/-- The pairing with a homology class commutes with integer multiples of the cohomology class. -/
theorem pairing_zsmul {Y : Type} [TopologicalSpace Y] (k : ℕ) (s : ℤ)
    (a : singularCohomology ℚ Y k) (z : singularHomology ℚ Y k) :
    pairing ℚ k (s • a) z = s * pairing ℚ k a z := by
  let P : singularCohomology ℚ Y k →+ ℚ :=
    { toFun a := pairing ℚ k a z
      map_zero' := congrArg (fun q ↦ (q.hom z).down)
        (map_zero ((TopCat.of Y).singularKronecker (R := singularCoefficient ℚ)
          (M := singularCoefficient ℚ) ℚ k))
      map_add' a b := congrArg (fun q ↦ (q.hom z).down)
        (map_add ((TopCat.of Y).singularKronecker (R := singularCoefficient ℚ)
          (M := singularCoefficient ℚ) ℚ k) a b) }
  exact (map_zsmul P s a).trans (zsmul_eq_mul _ _)

section Model

variable {X} {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [ChartedSpace F X] [IsManifold 𝓘(ℂ, F) ∞ X]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The top Chern number in positive dimension, with charts in a model that carries an inner
product. -/
private theorem topChernNumber_of_model {r : ℕ} (e : E ≃L[ℂ] (Fin (r + 1) → ℂ)) (f : E ≃L[ℂ] F)
    (hf : ∀ x : X, chartAt F x = (chartAt E x).transHomeomorph f.toHomeomorph) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ, F)) X
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e (r + 1)) = (TauCeti.eulerChar X : ℚ) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, F)) X
  have d : finrank ℂ F = r + 1 := (f.symm.trans e).toLinearEquiv.finrank_eq.trans (by simp)
  let b := pure E X e
  let := b.charted
  let := b.complex 1
  have : IsManifold 𝓘(ℂ, F) 1 X := .of_le (n := ∞) (by simp)
  let := modelTopology (H (r + 1)) (TangentSpace 𝓘(ℂ, H (r + 1)) : X → Type)
  let := isFiniteRank_model (H (r + 1)) (TangentSpace 𝓘(ℂ, H (r + 1)) : X → Type)
  let h := tangentHermitian b (Tangent.Hermitian.choose b)
  have hr (x : X) : finrank ℂ (TangentSpace 𝓘(ℂ, H (r + 1)) x) = r + 1 :=
    (finrank_fintype_fun_eq_card ℂ).trans (Fintype.card_fin _)
  let c := h.complexCohomologyEulerClass (r + 1) hr
  have ht : tangentChernInCoordinates E X e (r + 1) = singularEvenCohomologyOf ℚ X (r + 1) c :=
    evenChern_top (TangentSpace 𝓘(ℂ, H (r + 1)) : X → Type) h (r + 1) hr
  rw [ht, evenIntegral_eq_pairing_of_model X f hf e d]
  let f' : H (r + 1) ≃L[ℂ] F := e.symm.trans f
  have hf' (x : X) : chartAt F x = (chartAt (H (r + 1)) x).transHomeomorph f'.toHomeomorph := by
    rw [hf x]
    exact (transHomeomorph_symm_trans (chartAt E x) e f).symm
  let g : C(TotalSpace Unit (TangentSpace 𝓘(ℂ, H (r + 1)) : X → Type), TangentBundle 𝓘(ℂ, F) X) :=
    ⟨fun z ↦ ⟨z.proj, f' z.snd⟩,
      (continuous_tangentChange f' hf').comp (g := fun z : TangentBundle 𝓘(ℂ, H (r + 1)) X ↦
        (⟨z.proj, f' z.snd⟩ : TangentBundle 𝓘(ℂ, F) X))
          (continuous_unitTotalEquiv (H (r + 1)) (TangentSpace 𝓘(ℂ, H (r + 1)) : X → Type))⟩
  let η := complexEulerClass F (TangentSpace 𝓘(ℂ, F) : X → Type) d
  have hs : singularCohomologyRationalization X (2 * r + 2) η = orientationSign (2 * r + 1) • c :=
    rationalization_complexEulerClass h hr (G := (TangentSpace 𝓘(ℂ, F) : X → Type)) d
      (fun _ ↦ f'.toLinearEquiv) g fun _ ↦ rfl
  let o := complexFundamentalOrientation (E := F) X (r := r) d
  let ho := real_dimension_of_complex (r := r) d
  have hη : pairing ℚ (2 * r + 2) (singularCohomologyRationalization X (2 * r + 2) η)
      (singularHomologyRationalization X (2 * r + 2) (o.fundamentalClass ho)) =
        (TauCeti.eulerChar X : ℚ) :=
    (pairing_rational (2 * r + 2) η (o.fundamentalClass ho)).trans
      (congrArg (fun z : ℤ ↦ (z : ℚ))
        ((pairing_fundamental o ho η).trans (eval_tangentEuler_eq_eulerChar d)))
  rw [hs] at hη
  exact (pairing_zsmul (2 * r + 2) (orientationSign (2 * r + 1)) c _).symm.trans hη

end Model

/-- On a compact Hausdorff complex manifold with zero-dimensional model, the top Chern number
is the topological Euler characteristic. The supplied coordinate equivalence is used for the
Chern-number construction. The model and manifold lie in `Type`, matching the current Chern-number
construction. -/
private theorem topChernNumber_zeroInCoordinates (e : E ≃L[ℂ] (Fin 0 → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e 0) = (topologicalEulerChar X : ℚ) := by
  let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
  rw [topologicalEulerChar_eq_eulerChar]
  have : Subsingleton E := e.toEquiv.subsingleton
  rw [HolomorphicDeRham.eulerChar_eq_structure_of_subsingleton E X,
    structureEulerChar_eq_evenIntegral E X e, (tangentTodd_low E X e).1, tangentChern_zeroInCoordinates]

/-- **The top Chern number is the Euler characteristic.** On a compact Hausdorff complex manifold
`X` of any dimension `n`, connected or not, the integral of `cₙ(T_X)` is the topological Euler
characteristic. The coordinate equivalence is supplied for the Chern-number construction. The model
and manifold lie in `Type`, matching that construction. -/
private theorem topChernNumber_eq_eulerCharInCoordinates (e : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e n) = (topologicalEulerChar X : ℚ) := by
  cases n with
  | zero => exact topChernNumber_zeroInCoordinates E X e
  | succ r =>
    let : FiniteCWType X := FiniteCWType.of_isManifold (I := 𝓘(ℝ, E)) X
    rw [topologicalEulerChar_eq_eulerChar]
    let f : E ≃L[ℂ] EuclideanSpace ℂ (Fin (r + 1)) := e.trans (EuclideanSpace.equiv _ ℂ).symm
    let := SurfaceIndex.rechart f X
    let := SurfaceIndex.rechart_isManifold (X := X) f
    exact topChernNumber_of_model E e f fun _ ↦ rfl

/-- On a compact Hausdorff complex manifold, the top Chern number is the alternating sum of the
Betti numbers. The coordinate equivalence is supplied for the Chern-number construction. The model
and manifold lie in `Type`, matching that construction. -/
private theorem topChernNumber_eq_sum_bettiNumberInCoordinates (e : E ≃L[ℂ] (Fin n → ℂ)) :
    evenIntegralInCoordinates E X e (tangentChernInCoordinates E X e n) =
      ∑ i ∈ Finset.range (2 * n + 1), (-1 : ℚ) ^ i * ((bettiNumber X i).toNat : ℚ) := by
  have d : finrank ℝ E = 2 * n := by
    rw [finrank_real_eq_two_mul_finrank_complex, e.toLinearEquiv.finrank_eq,
      finrank_fintype_fun_eq_card, Fintype.card_fin]
  rw [topChernNumber_eq_eulerCharInCoordinates E X e, topologicalEulerChar_eq_sum_bettiNumber (E := E), d,
    Int.cast_sum]
  push_cast
  rfl

/-- The top Chern number of a compact Hausdorff complex manifold equals its topological Euler
characteristic. The model and manifold lie in `Type` as required by the comparison. -/
theorem topChernNumber_eq_eulerChar :
    evenIntegral E X (tangentChern E X (finrank ℂ E)) = (topologicalEulerChar X : ℚ) := by
  exact topChernNumber_eq_eulerCharInCoordinates E X (modelCoordinates E)

/-- In complex dimension zero, the top Chern number equals the Euler characteristic. The
finite-dimensional model assumption is retained because zero finrank alone does not imply it. -/
theorem topChernNumber_zero (d : finrank ℂ E = 0) :
    evenIntegral E X (tangentChern E X 0) = (topologicalEulerChar X : ℚ) := by
  simpa [d] using topChernNumber_eq_eulerChar E X

/-- The top Chern number is the alternating sum of the Betti numbers up to the real dimension. -/
theorem topChernNumber_eq_sum_bettiNumber :
    evenIntegral E X (tangentChern E X (finrank ℂ E)) =
      ∑ i ∈ Finset.range (2 * finrank ℂ E + 1),
        (-1 : ℚ) ^ i * ((bettiNumber X i).toNat : ℚ) := by
  exact topChernNumber_eq_sum_bettiNumberInCoordinates E X (modelCoordinates E)

end IndexInterop
