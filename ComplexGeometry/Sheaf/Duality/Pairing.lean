module

public import ComplexGeometry.Sheaf.Duality.Bundle
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.EncodingNaturality
public import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.FormDolbeault

/-!
# The duality pairing by integration

Serre duality as a perfect pairing of `H^q(N)` and `H^l(K ⊗ N^∨)`. On Dolbeault
classes its value is the integral of the product `v ∧ w` of the representatives,
where `v` has values in the bundle and `w` in the dual bundle. The isomorphism
`serreDualityEquiv` integrates `w ∧ v`. The two differ by `(-1)^q`.
-/

public noncomputable section

open Module TopologicalSpace IsManifold CategoryTheory
open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open HolBundle HolBundle.Presentation
open ComplexGeometry ComplexGeometry.ANNSComparison HolomorphicModule AnalyticGeometry.CartanSerre

namespace ComplexGeometry.SerreDuality

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Forms

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}

/-- Closed forms of type `(p,q)` for the Dolbeault operator. -/
abbrev closedDolbeaultForms {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ANNS.ChapterIII.ComplexTangent.H r) V)]
    (P : HolBundle.Presentation A V r)
    (p q : ℕ) :=
  ANNS.NonnegativeCohomology.cycles (P.dbar ⊤ p) q

/-- The class of a closed form of type `(p,q)`. -/
abbrev dolbeaultClass {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (ANNS.ChapterIII.ComplexTangent.H r) V)]
    {P : HolBundle.Presentation A V r}
    {p q : ℕ} : closedDolbeaultForms P p q →ₗ[ℂ] presentationDolbeaultCohomology P p q :=
  ANNS.NonnegativeCohomology.classOf _ (fun _ a ↦ P.dbar_square a) q

end Forms

/-- The integral of the evaluation pairing of closed bundle-valued forms on a sigma-compact space.
The pure atlas and supplied metric determine the integral. The bundle-valued form is on the left.
The Borel structure is used internally. The integral takes the `(n,n)` component and is zero
when `q + l ≠ n`. The Bochner integral is zero when the integrand is not integrable. The space lies
in `Type` because the atlas construction uses that universe. -/
@[expose] def serreFormIntegral {X : Type} [TopologicalSpace X] [SigmaCompactSpace X]
    {A : Atlas X} {n r q l : ℕ} {b : A.Pure n} {B : HolBundle.Object A r}
    (g : Fundamental.Metric b) (v : closedDolbeaultForms B.data 0 q)
    (w : closedDolbeaultForms (Dual.bundle B.data).data n l) : ℂ :=
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  (Partners.evaluation B.data).flip.integrate g v.val w.val

/-- On a compact Hausdorff space, the integral of the evaluation pairing does not depend on the
metric. -/
theorem serreFormIntegral_independent {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Atlas X} {n r q l : ℕ} {b : A.Pure n} {B : HolBundle.Object A r}
    (g G : Fundamental.Metric b) (v : closedDolbeaultForms B.data 0 q)
    (w : closedDolbeaultForms (Dual.bundle B.data).data n l) :
    serreFormIntegral g v w = serreFormIntegral G v w := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact (Partners.evaluation B.data).flip.integrate_independent g G v.val w.val

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable [T2Space M] [CompactSpace M] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
variable (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) {r : ℕ} (hf : HasLocalFrames N r)

/-- The pairing of complementary degrees, with the class of `N` on the left. The
factor `(-1)^q` exchanges the two forms in the integral that defines
`serreDualityEquiv`. For fixed classes, the value in coordinates `e` is the value in
`e'` times the determinant of `e ∘ e'.symm`. See `serrePairing_change` in
`ComplexGeometry.Sheaf.Duality.PairingCoordinates`. -/
@[expose] def serrePairing {q l : ℕ} (h : q + l = n) : moduleCohomology N q →ₗ[ℂ]
    moduleCohomology (dualCoefficients E M N) l →ₗ[ℂ] ℂ :=
  (-1 : ℂ) ^ q • (serreDualityEquiv E M e N hf h).toLinearMap

theorem serrePairing_apply {q l : ℕ} (h : q + l = n) (x : moduleCohomology N q)
    (y : moduleCohomology (dualCoefficients E M N) l) :
    serrePairing E M e N hf h x y = (-1 : ℂ) ^ q * serreDualityEquiv E M e N hf h x y := rfl

/-- Holomorphic forms of type `(n,0)` with values in the dual bundle are sections
of `K ⊗ N^∨`. -/
@[expose] def dualFormCoefficients : FormCoefficients E M e (Dual.bundle (framedBundle E M e N hf).data)
    (dualCoefficients E M N) n :=
  (twistBundleIso E M e N).symm ≪≫
    Serre.twistSheaf (ANNSComparison.pure E M e) (framedBundleIso E M e N hf)

/-- Classes of forms of type `(n,l)` with values in the dual of the bundle recovered
from `N`. `dualBundleRecoveredEquiv` compares the associated classes with those of
the bundle recovered from the dual frames through sheaf cohomology. An isomorphism
of the two bundles is not constructed. -/
@[expose] def dualDolbeaultEquiv (l : ℕ) :
    presentationDolbeaultCohomology (Dual.bundle (framedBundle E M e N hf).data).data n l ≃ₗ[ℂ]
      moduleCohomology (dualCoefficients E M N) l :=
  formDolbeaultEquiv E M e (dualFormCoefficients E M e N hf) l

/-- The comparison of forms in the dual bundle, through the comparison used by
the vendored duality. -/
private theorem dualDolbeaultEquiv_eq (l : ℕ) : dualDolbeaultEquiv E M e N hf l =
    (Serre.twisted (ANNSComparison.pure E M e) (framedBundleIso E M e N hf) l).trans
      (groupDualBundle E M e N l) :=
  LinearEquiv.ext fun w ↦ (throughIso_serreComparison E M e
    (Tangent.omegaEncoding (ANNSComparison.pure E M e) n
      (Dual.bundle (framedBundle E M e N hf).data))
    (Serre.twistSheaf (ANNSComparison.pure E M e) (framedBundleIso E M e N hf))
    (twistBundleIso E M e N) l w).symm

variable {M} in
/-- The duality of the comparison on classes of forms, for the chosen metric. -/
private theorem groupEquiv_dolbeault {A : Atlas M} {F : Serre.Coefficients A} {B : HolBundle.Object A r}
    (b : A.Pure n) (u : F ≅ B.sheaf) {q l : ℕ} (h : q + l = n) (v : Dolbeault.Dol B.data 0 q)
    (w : Dolbeault.Dol (Dual.bundle B.data).data n l) :
    let := borel M
    let : BorelSpace M := ⟨rfl⟩
    groupEquiv b u h (Serre.ordinary b u q v) (Serre.twisted b u l w) =
      (Partners.evaluation B.data).pairingDol (Tangent.Hermitian.choose b) 0 q n l v w := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  change (Partners.evaluation B.data).dolIso (Tangent.Hermitian.choose b) (Nat.zero_add n) h
    ((Serre.ordinary b u q).symm (Serre.ordinary b u q v))
      ((Serre.twisted b u l).symm (Serre.twisted b u l w)) = _
  rw [LinearEquiv.symm_apply_apply,LinearEquiv.symm_apply_apply]
  rfl

/-- The isomorphism on classes of forms, for any metric on the manifold. The form
in the dual bundle is on the left. -/
theorem serreDualityEquiv_dolbeault (g : Fundamental.Metric (ANNSComparison.pure E M e)) {q l : ℕ}
    (h : q + l = n) (v : Dolbeault.Dol (framedBundle E M e N hf).data 0 q)
    (w : Dolbeault.Dol (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    let := borel M
    let : BorelSpace M := ⟨rfl⟩
    serreDualityEquiv E M e N hf h (dolbeaultEquiv E M e N hf q v) (dualDolbeaultEquiv E M e N hf l w) =
      (Partners.evaluation (framedBundle E M e N hf).data).pairingDol g 0 q n l v w := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  let b := ANNSComparison.pure E M e
  let u := framedBundleIso E M e N hf
  let P := Partners.evaluation (framedBundle E M e N hf).data
  have h₁ : serreDualityEquiv E M e N hf h (dolbeaultEquiv E M e N hf q v)
      (dualDolbeaultEquiv E M e N hf l w) =
        groupEquiv b u h (Serre.ordinary b u q v) (Serre.twisted b u l w) := by
    refine (serreDualityOf_apply E M e u h _ _).trans ?_
    have hv : (groupComparison E M e N q).symm (dolbeaultEquiv E M e N hf q v) =
        Serre.ordinary b u q v := (groupComparison E M e N q).symm_apply_apply _
    have hw : (groupDualBundle E M e N l).symm (dualDolbeaultEquiv E M e N hf l w) =
        Serre.twisted b u l w := by
      rw [dualDolbeaultEquiv_eq]
      exact (groupDualBundle E M e N l).symm_apply_apply _
    rw [hv,hw]
  have h₂ := LinearMap.congr_fun (LinearEquiv.congr_fun
    (P.dolIso_independent (Tangent.Hermitian.choose b) g (Nat.zero_add n) h) v) w
  exact h₁.trans ((groupEquiv_dolbeault b u h v w).trans h₂)

/-- The value on classes of forms, for any metric on the manifold. The form with
values in the bundle is on the left. -/
theorem serrePairing_dolbeault (g : Fundamental.Metric (ANNSComparison.pure E M e)) {q l : ℕ}
    (h : q + l = n) (v : Dolbeault.Dol (framedBundle E M e N hf).data 0 q)
    (w : Dolbeault.Dol (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    let := borel M
    let : BorelSpace M := ⟨rfl⟩
    serrePairing E M e N hf h (dolbeaultEquiv E M e N hf q v) (dualDolbeaultEquiv E M e N hf l w) =
      (Partners.evaluation (framedBundle E M e N hf).data).flip.pairingDol g n l 0 q w v := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hs : (-1 : ℂ) ^ ((n + l) * (0 + q)) = (-1) ^ q := by
    apply neg_one_pow_congr
    subst h
    simp only [Nat.even_mul,Nat.even_add,zero_add]
    tauto
  refine Eq.trans ?_ ((Partners.evaluation (framedBundle E M e N hf).data).pairingDol_flip
    g v w).symm
  exact congrArg₂ (· * ·) hs.symm (serreDualityEquiv_dolbeault E M e N hf g h v w)

/-- On a compact Hausdorff complex manifold, the value on representatives is the integral of
`v ∧ w`, with the form in the bundle on the left. Local frames are supplied and `q + l = n`. -/
theorem serrePairing_integral (g : Fundamental.Metric (ANNSComparison.pure E M e)) {q l : ℕ}
    (h : q + l = n)
    (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
    (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l) :
    serrePairing E M e N hf h (dolbeaultEquiv E M e N hf q (dolbeaultClass v))
      (dualDolbeaultEquiv E M e N hf l (dolbeaultClass w)) =
      serreFormIntegral g v w := by
  let := borel M
  let : BorelSpace M := ⟨rfl⟩
  exact serrePairing_dolbeault E M e N hf g h _ _

include hf in
theorem finiteDimensional_dualCoefficients (l : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (dualCoefficients E M N) l) := by
  let c : E ≃L[ℂ] (Fin (finrank ℂ E) → ℂ) :=
    ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun ℂ).symm
  exact FormCoefficients.finiteDimensional_cohomology E M c (dualFormCoefficients E M c N hf) l

theorem isPerfPair_serrePairing {q l : ℕ} (h : q + l = n) :
    (serrePairing E M e N hf h).IsPerfPair := by
  have := finiteDimensional_dualCoefficients E M N hf l
  exact LinearMap.IsPerfPair.of_bijective _ ((serreDualityEquiv E M e N hf h).trans
    (LinearEquiv.smulOfNeZero ℂ _ ((-1 : ℂ) ^ q)
      (pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)))).bijective

end ComplexGeometry.SerreDuality
