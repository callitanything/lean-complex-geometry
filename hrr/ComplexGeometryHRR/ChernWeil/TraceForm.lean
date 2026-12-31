module

public import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Leibniz
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.Assoc
public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.HomotopyInvariance
public import Mathlib.Geometry.Manifold.Instances.Icc

/-!
# Trace forms of a connection

Let `d + A` be a connection on a trivial bundle, given by a one-form with values in an algebra, and
let `F = dA + A ∧ A` be its curvature. A function or form `θ` of even degree is parallel if
`dθ = θ ∧ A - A ∧ θ`. For a parallel idempotent `p` and a linear map `τ` with `τ (ab) = τ (ba)` the
forms `τ (p F^k)` are closed, and their classes do not depend on the connection for which `p` is
parallel.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open TauCeti
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {k l m : ℕ}

/-- The product of two forms with values in an algebra. -/
abbrev mulForm : SmoothForm I M B k →ₗ[ℝ] SmoothForm I M B l →ₗ[ℝ] SmoothForm I M B (k + l) :=
  SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ B)

/-- The same form in an equal degree. -/
abbrev castForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : k = l) :
    SmoothForm I M F k ≃ₗ[ℝ] SmoothForm I M F l :=
  LinearEquiv.cast (R := ℝ) (M := fun q : ℕ ↦ SmoothForm I M F q) h

theorem mulForm_cast_left (h : k = l) (φ : SmoothForm I M B k) (ψ : SmoothForm I M B m) :
    mulForm (castForm h φ) ψ = castForm (congrArg (· + m) h) (mulForm φ ψ) := by
  subst h; rfl

theorem mulForm_cast_right (h : k = l) (φ : SmoothForm I M B k) (ψ : SmoothForm I M B m) :
    mulForm ψ (castForm h φ) = castForm (congrArg (m + ·) h) (mulForm ψ φ) := by
  subst h; rfl

theorem castForm_castForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : k = l)
    (h' : l = m) (φ : SmoothForm I M F k) :
    castForm h' (castForm h φ) = castForm (h.trans h') φ := by
  subst h; subst h'; rfl

theorem mextDeriv_castForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : k = l)
    (φ : SmoothForm I M F k) : mextDerivₗ I l (castForm h φ) =
      castForm (congrArg (· + 1) h) (mextDerivₗ I k φ) := by
  subst h; rfl

theorem mulForm_assoc (φ : SmoothForm I M B k) (ψ : SmoothForm I M B l) (χ : SmoothForm I M B m) :
    mulForm (mulForm φ ψ) χ = castForm (Nat.add_assoc k l m).symm (mulForm φ (mulForm ψ χ)) := by
  apply Subtype.ext
  ext x v
  simp only [SmoothForm.cast_apply, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_assoc _ _ _ _ _ _ _ _ mul_assoc _ _ _ v

theorem mextDeriv_mulForm_even (h : Even k) (φ : SmoothForm I M B k) (ψ : SmoothForm I M B l) :
    mextDerivₗ I (k + l) (mulForm φ ψ) =
      castForm (by omega) (mulForm (mextDerivₗ I k φ) ψ) +
        castForm (by omega) (mulForm φ (mextDerivₗ I l ψ)) := by
  rw [SmoothForm.mextDerivₗ_wedgeWith, h.neg_one_pow, one_smul]

theorem mextDeriv_mulForm_odd (h : Odd k) (φ : SmoothForm I M B k) (ψ : SmoothForm I M B l) :
    mextDerivₗ I (k + l) (mulForm φ ψ) =
      castForm (by omega) (mulForm (mextDerivₗ I k φ) ψ) -
        castForm (by omega) (mulForm φ (mextDerivₗ I l ψ)) := by
  have hn (χ : SmoothForm I M B (k + l + 1)) : (-1 : ℝ) • χ = -χ := by
    apply Subtype.ext
    ext x v
    exact neg_one_smul ℝ (χ.val x v)
  rw [SmoothForm.mextDerivₗ_wedgeWith, h.neg_one_pow, sub_eq_add_neg]
  exact congrArg _ (hn _)

/-- A form is parallel from the connection `d + A'` to the connection `d + A` if its covariant
derivative vanishes. The definition is used for forms of even degree. -/
def IsParallel (A A' : SmoothForm I M B 1) (θ : SmoothForm I M B k) : Prop :=
  mextDerivₗ I k θ = mulForm θ A' - castForm (Nat.add_comm 1 k) (mulForm A θ)

theorem IsParallel.mul {A A' A'' : SmoothForm I M B 1} {θ : SmoothForm I M B k}
    {η : SmoothForm I M B l} (hk : Even k) (hθ : IsParallel A A' θ) (hη : IsParallel A' A'' η) :
    IsParallel A A'' (mulForm θ η) := by
  rw [IsParallel, mextDeriv_mulForm_even hk, hθ, hη]
  simp only [map_sub, LinearMap.sub_apply, mulForm_cast_left, mulForm_cast_right,
    mulForm_assoc, castForm_castForm]
  abel

/-- The curvature `dA + A ∧ A`. -/
def curvature (A : SmoothForm I M B 1) : SmoothForm I M B 2 :=
  mextDerivₗ I 1 A + mulForm A A

theorem mextDeriv_mextDeriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : SmoothForm I M F k) : mextDerivₗ I (k + 1) (mextDerivₗ I k φ) = 0 :=
  LinearMap.congr_fun (mextDerivₗ_comp_mextDerivₗ I (F := F) k) φ

/-- The Bianchi identity. -/
theorem isParallel_curvature (A : SmoothForm I M B 1) : IsParallel A A (curvature A) := by
  have h : mextDerivₗ I 2 (mulForm A A) = _ := mextDeriv_mulForm_odd odd_one A A
  rw [IsParallel, curvature, map_add, mextDeriv_mextDeriv, zero_add, h]
  have ha : mulForm (mulForm A A) A = castForm (Nat.add_comm 1 2) (mulForm A (mulForm A A)) :=
    mulForm_assoc A A A
  simp only [map_add, LinearMap.add_apply]
  rw [ha, add_sub_add_right_eq_sub]
  rfl

/-- A parallel form of even degree intertwines the two curvatures. -/
theorem IsParallel.curvature_comm {A A' : SmoothForm I M B 1} {θ : SmoothForm I M B k}
    (hk : Even k) (h : IsParallel A A' θ) :
    castForm (Nat.add_comm 2 k) (mulForm (curvature A) θ) = mulForm θ (curvature A') := by
  have hd := mextDeriv_mextDeriv θ
  rw [h, map_sub] at hd
  rw [mextDeriv_castForm, mextDeriv_mulForm_even hk, mextDeriv_mulForm_odd odd_one, h] at hd
  simp only [curvature, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    mulForm_cast_left, mulForm_cast_right, mulForm_assoc, castForm_castForm] at hd ⊢
  have h₁ : mulForm (mulForm A A) θ =
      castForm (Nat.add_assoc 1 1 k).symm (mulForm A (mulForm A θ)) := mulForm_assoc A A θ
  have h₂ : castForm (Nat.add_comm 2 k) (mulForm (mulForm A A) θ) =
      castForm (by omega : 1 + (1 + k) = k + 2) (mulForm A (mulForm A θ)) :=
    (congrArg _ h₁).trans (castForm_castForm _ _ _)
  refine (congrArg _ h₂).trans ?_
  have key {G : Type _} [AddCommGroup G] (a b c d e : G) (h : a - b + c - (d - (b - e)) = 0) :
      d + e = c + a := by
    rw [← sub_eq_zero, ← neg_eq_zero, ← h]
    abel
  exact key _ _ _ _ _ hd

/-- The powers of the curvature with a factor on the left. -/
def curvaturePower (A : SmoothForm I M B 1) (p : SmoothForm I M B 0) :
    (k : ℕ) → SmoothForm I M B (2 * k)
  | 0 => p
  | k + 1 => mulForm (curvaturePower A p k) (curvature A)

theorem isParallel_curvaturePower {A : SmoothForm I M B 1} {p : SmoothForm I M B 0}
    (hp : IsParallel A A p) (k : ℕ) : IsParallel A A (curvaturePower A p k) := by
  induction k with
  | zero => exact hp
  | succ k ih => exact ih.mul (even_two_mul k) (isParallel_curvature A)

theorem mapCoeff_castForm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : F →L[ℝ] G) (h : k = l) (φ : SmoothForm I M F k) :
    SmoothForm.mapCoeff L (castForm h φ) = castForm h (SmoothForm.mapCoeff L φ) := by
  subst h; rfl

section Trace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : B →L[ℝ] F)

/-- The pairing defined by the product and a linear map. -/
def tracePairing : B →L[ℝ] B →L[ℝ] F :=
  (ContinuousLinearMap.compL ℝ B B F τ) ∘L ContinuousLinearMap.mul ℝ B

theorem mapCoeff_mulForm_apply (θ : SmoothForm I M B k) (η : SmoothForm I M B l) (x : M)
    (v : Fin (k + l) → TangentSpace I x) : (SmoothForm.mapCoeff τ (mulForm θ η)).val x v =
      RoughForm.wedgeWith (tracePairing τ) θ.val η.val x v := by
  rw [SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply, SmoothForm.coe_wedgeWith,
    RoughForm.wedgeWith_apply, RoughForm.wedgeWith_apply, map_smul, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ ↦ ?_)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, tracePairing]

variable (hτ : ∀ a b, τ (a * b) = τ (b * a))

include hτ

/-- A trace of a product of two forms does not depend on their order, if one degree is even. -/
theorem trace_mulForm_comm (h : Even (k * l)) (θ : SmoothForm I M B k) (η : SmoothForm I M B l) :
    SmoothForm.mapCoeff τ (mulForm θ η) =
      castForm (Nat.add_comm l k) (SmoothForm.mapCoeff τ (mulForm η θ)) := by
  apply Subtype.ext
  ext x v
  rw [SmoothForm.cast_apply, mapCoeff_mulForm_apply, mapCoeff_mulForm_apply,
    RoughForm.wedgeWith_comm (tracePairing τ) hτ, h.neg_one_pow, one_smul]

/-- The trace of the product of a form of odd degree with itself vanishes. -/
theorem trace_mul_self (h : Odd k) (θ : SmoothForm I M B k) :
    SmoothForm.mapCoeff τ (mulForm θ θ) = 0 := by
  apply Subtype.ext
  ext x v
  rw [mapCoeff_mulForm_apply]
  have hc := RoughForm.wedgeWith_comm (tracePairing τ) hτ θ.val θ.val x v
  rw [(h.mul h).neg_one_pow, neg_one_smul] at hc
  have h0 {a : F} (ha : a = -a) : a = 0 := by
    have h2 : (2 : ℝ) • a = 0 := by
      rw [two_smul]
      nth_rewrite 1 [ha]
      exact neg_add_cancel a
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  exact h0 hc

end Trace

/-- The trace of the curvature is the derivative of the trace of the connection form. -/
theorem trace_curvature {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (τ : B →L[ℝ] F)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (A : SmoothForm I M B 1) :
    SmoothForm.mapCoeff τ (curvature A) = mextDerivₗ I 1 (SmoothForm.mapCoeff τ A) := by
  rw [curvature, map_add, SmoothForm.mextDerivₗ_mapCoeff]
  exact (congrArg (_ + ·) (trace_mul_self τ hτ odd_one A)).trans (add_zero _)

/-- A trace of a parallel form of even degree is closed. -/
theorem mextDeriv_trace_eq_zero {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : B →L[ℝ] F) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {A : SmoothForm I M B 1}
    {θ : SmoothForm I M B k} (hk : Even k) (h : IsParallel A A θ) :
    mextDerivₗ I k (SmoothForm.mapCoeff τ θ) = 0 := by
  rw [SmoothForm.mextDerivₗ_mapCoeff, h, map_sub, sub_eq_zero, mapCoeff_castForm]
  exact trace_mulForm_comm τ hτ (hk.mul_right 1) θ A

theorem curvaturePower_mul_right {A A' : SmoothForm I M B 1} {S : SmoothForm I M B 0}
    (h : IsParallel A A' S) (θ : SmoothForm I M B 0) (k : ℕ) :
    mulForm (curvaturePower A θ k) S = curvaturePower A' (mulForm θ S) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hc : mulForm (curvature A) S = castForm (Nat.add_comm 0 2) (mulForm S (curvature A')) := by
      rw [← h.curvature_comm Even.zero, castForm_castForm]
      rfl
    change mulForm (mulForm (curvaturePower A θ k) (curvature A)) S =
      mulForm (curvaturePower A' (mulForm θ S) k) (curvature A')
    rw [← ih, mulForm_assoc, hc, mulForm_cast_right, castForm_castForm]
    exact (mulForm_assoc (curvaturePower A θ k) S (curvature A')).symm

theorem curvaturePower_mul_left (A : SmoothForm I M B 1) (θ η : SmoothForm I M B 0) (k : ℕ) :
    curvaturePower A (mulForm θ η) k =
      castForm (Nat.zero_add (2 * k)) (mulForm θ (curvaturePower A η k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change mulForm (curvaturePower A (mulForm θ η) k) (curvature A) =
      castForm _ (mulForm θ (mulForm (curvaturePower A η k) (curvature A)))
    rw [ih, mulForm_cast_left, mulForm_assoc, castForm_castForm]

/-- If `S` is parallel from the connection `A'` to the connection `A`, then `τ (S T F_A^k)` and
`τ (T S F_A'^k)` agree for every function `T`. -/
theorem trace_curvaturePower_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (τ : B →L[ℝ] F) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {A A' : SmoothForm I M B 1}
    {S : SmoothForm I M B 0} (h : IsParallel A A' S) (T : SmoothForm I M B 0) (k : ℕ) :
    SmoothForm.mapCoeff τ (curvaturePower A (mulForm S T) k) =
      SmoothForm.mapCoeff τ (curvaturePower A' (mulForm T S) k) := by
  rw [curvaturePower_mul_left, mapCoeff_castForm, trace_mulForm_comm τ hτ (by simp),
    castForm_castForm,
    curvaturePower_mul_right h]
  rfl

section Pullback

variable {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 2 N]
  {f : N → M} (hf : ContMDiff J I ∞ f)

theorem pullback_mulForm (φ : SmoothForm I M B k) (ψ : SmoothForm I M B l) :
    SmoothForm.mpullback f hf (mulForm φ ψ) =
      mulForm (SmoothForm.mpullback f hf φ) (SmoothForm.mpullback f hf ψ) := by
  apply Subtype.ext
  rw [SmoothForm.coe_mpullback, SmoothForm.coe_wedgeWith, SmoothForm.coe_wedgeWith,
    SmoothForm.coe_mpullback, SmoothForm.coe_mpullback, mpullback_wedgeWith]

theorem pullback_castForm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (h : k = l)
    (φ : SmoothForm I M F k) :
    SmoothForm.mpullback f hf (castForm h φ) = castForm h (SmoothForm.mpullback f hf φ) := by
  subst h; rfl

theorem pullback_curvature (A : SmoothForm I M B 1) :
    SmoothForm.mpullback f hf (curvature A) = curvature (SmoothForm.mpullback f hf A) := by
  rw [curvature, map_add, ← SmoothForm.mextDerivₗ_mpullback]
  exact congrArg _ (pullback_mulForm hf A A)

theorem pullback_curvaturePower (A : SmoothForm I M B 1) (p : SmoothForm I M B 0) (k : ℕ) :
    SmoothForm.mpullback f hf (curvaturePower A p k) =
      curvaturePower (SmoothForm.mpullback f hf A) (SmoothForm.mpullback f hf p) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change SmoothForm.mpullback f hf (mulForm _ _) = mulForm _ _
    rw [pullback_mulForm, ih, pullback_curvature]

theorem IsParallel.pullback {A A' : SmoothForm I M B 1} {θ : SmoothForm I M B k}
    (h : IsParallel A A' θ) : IsParallel (SmoothForm.mpullback f hf A)
      (SmoothForm.mpullback f hf A') (SmoothForm.mpullback f hf θ) := by
  rw [IsParallel, SmoothForm.mextDerivₗ_mpullback, h, map_sub, pullback_castForm,
    pullback_mulForm, pullback_mulForm]

end Pullback

section Independence

/-- Multiplication of a form by a smooth function. -/
def functionMul (t : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I M B k) : SmoothForm I M B k :=
  SmoothForm.wedgeWith ((ContinuousLinearMap.lsmul ℝ ℝ).flip) φ (SmoothForm.ofFunction t)

theorem functionMul_apply (t : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) (φ : SmoothForm I M B k) (x : M)
    (v : Fin k → TangentSpace I x) : (functionMul t φ).val x v = t x • φ.val x v := by
  rw [functionMul, SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply_zero_right,
    SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
  rfl

theorem mulForm_zero_left_apply (p : SmoothForm I M B 0) (a : SmoothForm I M B k) (x : M)
    (v : Fin (0 + k) → TangentSpace I x) :
    (mulForm p a).val x v = p.val x 0 * a.val x (v ∘ Fin.cast (Nat.zero_add k).symm) := by
  rw [SmoothForm.coe_wedgeWith, RoughForm.wedgeWith_apply']
  exact ContinuousAlternatingMap.pairedWedge_apply_zero_left _ _ _ _ v

theorem mulForm_zero_right_apply (p : SmoothForm I M B 0) (a : SmoothForm I M B k) (x : M)
    (v : Fin k → TangentSpace I x) : (mulForm a p).val x v = a.val x v * p.val x 0 := by
  rw [SmoothForm.coe_wedgeWith]
  exact RoughForm.wedgeWith_apply_zero_right _ _ _ _ _

/-- A form commutes with `p` if the two products are equal. -/
def CommutesWith (p : SmoothForm I M B 0) (a : SmoothForm I M B 1) : Prop :=
  mulForm a p = castForm (Nat.add_comm 0 1) (mulForm p a)

theorem commutesWith_iff {p : SmoothForm I M B 0} {a : SmoothForm I M B 1} :
    CommutesWith p a ↔ ∀ x v, a.val x v * p.val x 0 = p.val x 0 * a.val x v := by
  have h (x : M) (v : Fin 1 → TangentSpace I x) :
      (castForm (Nat.add_comm 0 1) (mulForm p a)).val x v = p.val x 0 * a.val x v := by
    rw [SmoothForm.cast_apply, mulForm_zero_left_apply]
    rfl
  constructor
  · intro hc x v
    rw [← h, ← hc, mulForm_zero_right_apply]
  · intro hc
    apply Subtype.ext
    ext x v
    rw [h, mulForm_zero_right_apply, hc]

theorem CommutesWith.functionMul {p : SmoothForm I M B 0} {a : SmoothForm I M B 1}
    (h : CommutesWith p a) (t : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯) : CommutesWith p (functionMul t a) := by
  rw [commutesWith_iff] at h ⊢
  intro x v
  rw [functionMul_apply, smul_mul_assoc, mul_smul_comm, h]

/-- Two connections for which `p` is parallel differ by a form that commutes with `p`. -/
theorem isParallel_iff_commutesWith {A : SmoothForm I M B 1} {p : SmoothForm I M B 0}
    (h : IsParallel A A p) (a : SmoothForm I M B 1) :
    IsParallel (A + a) (A + a) p ↔ CommutesWith p a := by
  have hz : mulForm p A - castForm (Nat.add_comm 1 0) (mulForm A p) = mextDerivₗ I 0 p := h.symm
  rw [IsParallel, map_add, map_add, LinearMap.add_apply, map_add, add_sub_add_comm, hz,
    left_eq_add, sub_eq_zero, CommutesWith]
  constructor
  · intro e
    rw [e, castForm_castForm]
    rfl
  · intro e
    rw [e, castForm_castForm]
    rfl

theorem CommutesWith.pullback {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 2 N] {f : N → M} (hf : ContMDiff J I ∞ f) {p : SmoothForm I M B 0}
    {a : SmoothForm I M B 1} (h : CommutesWith p a) :
    CommutesWith (SmoothForm.mpullback f hf p) (SmoothForm.mpullback f hf a) := by
  rw [CommutesWith, ← pullback_mulForm, h, pullback_castForm, pullback_mulForm]

omit [IsManifold I 2 M] in
variable (M I) in
/-- The coordinate of the line. -/
def lineCoordinate : C^∞⟮I.prod 𝓘(ℝ, ℝ), M × ℝ; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨Prod.snd, contMDiff_snd⟩

/-- The connection that joins two connections on the product with the line. -/
def joinConnection (A a : SmoothForm I M B 1) :
    SmoothForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) B 1 :=
  SmoothForm.mpullback Prod.fst contMDiff_fst A +
    functionMul (lineCoordinate M I) (SmoothForm.mpullback Prod.fst contMDiff_fst a)

omit [IsManifold I 2 M] in
theorem contMDiff_slice (t : ℝ) : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun x : M ↦ (x, t)) :=
  contMDiff_id.prodMk contMDiff_const

theorem slice_fst (p : SmoothForm I M B k) (t : ℝ) :
    SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_slice (I := I) t)
      (SmoothForm.mpullback (Prod.fst : M × ℝ → M) (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ))) p) =
        p := by
  have h := LinearMap.congr_fun (SmoothForm.mpullback_comp (F := B) (k := k) (fun x : M ↦ (x, t))
    (Prod.fst : M × ℝ → M) (contMDiff_slice (I := I) t) (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)))) p
  exact h.symm.trans (LinearMap.congr_fun SmoothForm.mpullback_id p)

theorem pullback_functionMul {E' H' N : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold J 2 N] {f : N → M} (hf : ContMDiff J I ∞ f) (t : C^∞⟮I, M; 𝓘(ℝ, ℝ), ℝ⟯)
    (φ : SmoothForm I M B k) : SmoothForm.mpullback f hf (functionMul t φ) =
      functionMul (t.comp ⟨f, hf⟩) (SmoothForm.mpullback f hf φ) := by
  apply Subtype.ext
  ext x v
  rw [functionMul_apply, SmoothForm.mpullback_apply, SmoothForm.mpullback_apply]
  exact functionMul_apply t φ (f x) _

theorem slice_joinConnection (A a : SmoothForm I M B 1) (t : ℝ) :
    SmoothForm.mpullback (fun x : M ↦ (x, t)) (contMDiff_slice (I := I) t)
      (joinConnection A a) = A + t • a := by
  rw [joinConnection, map_add, slice_fst, pullback_functionMul, slice_fst]
  refine congrArg _ (Subtype.ext ?_)
  ext x v
  exact functionMul_apply _ a x v

end Independence

/-- The closed trace form of a connection for which `p` is parallel. -/
def traceForm (τ : B →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {A : SmoothForm I M B 1}
    {p : SmoothForm I M B 0} (h : IsParallel A A p) (k : ℕ) : closedForms I M (2 * k) :=
  ⟨SmoothForm.mapCoeff τ (curvaturePower A p k), (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mpr
    (mextDeriv_trace_eq_zero τ hτ (even_two_mul k) (isParallel_curvaturePower h k))⟩

/-- The class of the trace form does not depend on the connection. -/
theorem mk_traceForm_eq [IsManifold I ∞ M] (τ : B →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {A A' : SmoothForm I M B 1} {p : SmoothForm I M B 0} (h : IsParallel A A p)
    (h' : IsParallel A' A' p) (k : ℕ) :
    deRhamCohomology.mk I (2 * k) (traceForm τ hτ h k) =
      deRhamCohomology.mk I (2 * k) (traceForm τ hτ h' k) := by
  have ha : CommutesWith p (A' - A) := (isParallel_iff_commutesWith h _).mp (by
    rwa [add_sub_cancel])
  let q := SmoothForm.mpullback (Prod.fst : M × ℝ → M) (contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ))) p
  have hj : IsParallel (joinConnection A (A' - A)) (joinConnection A (A' - A)) q :=
    (isParallel_iff_commutesWith (h.pullback contMDiff_fst) _).mpr
      ((ha.pullback contMDiff_fst).functionMul _)
  have hs (t : ℝ) (C : SmoothForm I M B 1) (hC : A + t • (A' - A) = C) (hp : IsParallel C C p) :
      deRhamCohomology.map (fun x : M ↦ (x, t)) (contMDiff_slice (I := I) t) (2 * k)
        (deRhamCohomology.mk (I.prod 𝓘(ℝ, ℝ)) (2 * k) (traceForm τ hτ hj k)) =
          deRhamCohomology.mk I (2 * k) (traceForm τ hτ hp k) := by
    rw [deRhamCohomology.map_mk]
    refine congrArg _ (Subtype.ext ?_)
    have hv {f : M → M × ℝ} (hf : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞ f)
        (θ : SmoothForm (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) B (2 * k)) :
        SmoothForm.mpullback f hf (SmoothForm.mapCoeff τ θ) =
          SmoothForm.mapCoeff τ (SmoothForm.mpullback f hf θ) := by
      apply Subtype.ext
      ext x v
      simp
    refine (closedForms.coe_mpullback _ _ _ _).trans ((hv _ _).trans (congrArg _ ?_))
    rw [pullback_curvaturePower, slice_joinConnection, hC]
    exact congrArg (fun r ↦ curvaturePower C r k) (slice_fst p t)
  have hF : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : M × Set.Icc (0 : ℝ) 1 ↦ (z.1, (z.2 : ℝ))) :=
    contMDiff_fst.prodMk (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  have hm := deRhamCohomology.map_eq_of_homotopy (k := 2 * k)
    (contMDiff_slice (I := I) (M := M) 0) (contMDiff_slice (I := I) (M := M) 1)
    hF (fun _ ↦ rfl) (fun _ ↦ rfl)
  rw [← hs 0 A (by simp) h, ← hs 1 A' (by simp) h', hm]

end IndexInterop.ChernWeil
