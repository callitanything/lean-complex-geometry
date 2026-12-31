module

public import ComplexGeometryHRR.ChernWeil.EmbeddedFlag
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities

/-!
# Chern classes and trace classes of an embedded bundle

Let `p` be a smooth projection onto a bundle embedded in a product with a Hermitian space `V`, and
let `F` be the curvature of a connection for which `p` is parallel, here `2p dp - dp`. The classes
of `(i/2π)^k tr (p F^k)` are the power sums of the Chern roots, so they satisfy Newton's identities
together with the topological Chern classes.

The hypothesis `2 ≤ dim V` comes from the comparison on projective space. It is no restriction,
because `V` can be enlarged.
-/

@[expose] public section
noncomputable section
namespace IndexInterop.ChernWeil
open CategoryTheory AtiyahSinger AtiyahSinger.ComplexBundle Bundle Finset
open scoped Bundle InnerProductSpace Topology Manifold ContDiff

section Coefficients

variable {X : Type} [TopologicalSpace X]

/-- The image of an integral class of degree `2k` in the ring of even complex cohomology. -/
def evenClass (k : ℕ) (a : singularCohomology ℤ X (2 * k)) : SingularEvenCohomology ℂ X :=
  singularEvenCohomologyOf ℂ X k (complexClass a)

theorem evenClass_add (k : ℕ) (a b : singularCohomology ℤ X (2 * k)) :
    evenClass k (a + b) = evenClass k a + evenClass k b := by
  rw [evenClass, complexClass_add, map_add]
  rfl

theorem evenClass_one : evenClass 0 (singularCohomologyOne ℤ X) = 1 :=
  (congrArg (singularEvenCohomologyOf ℂ X 0) (singularCohomologyChangeCoefficients_one ℂ X)).trans
    (singularEvenCohomologyOf_one ℂ X)

theorem evenClass_cup (p q : ℕ) (a : singularCohomology ℤ X (2 * p))
    (b : singularCohomology ℤ X (2 * q)) :
    evenClass (p + q) (singularCohomologyEvenCup ℤ X p q a b) = evenClass p a * evenClass q b := by
  rw [evenClass, evenClass, evenClass, ← singularEvenCohomologyOf_cup]
  refine congrArg (singularEvenCohomologyOf ℂ X (p + q)) ?_
  have ht {n m : ℕ} (h : n = m) (c : singularCohomology ℤ X n) :
      complexClass ((eqToIso (congrArg (singularCohomology ℤ X) h)).hom c) =
        (eqToIso (congrArg (singularCohomology ℂ X) h)).hom (complexClass c) := by
    subst h
    rfl
  refine (ht (Nat.mul_add 2 p q).symm (singularCohomologyCup ℤ X (2 * p) (2 * q) a b)).trans ?_
  exact congrArg (eqToIso (congrArg (singularCohomology ℂ X) (Nat.mul_add 2 p q).symm)).hom
    (singularCohomologyChangeCoefficients_cup ℂ X (2 * p) (2 * q) a b)

theorem evenClass_transport {p q : ℕ} (h : p = q) (a : singularCohomology ℤ X (2 * p)) :
    evenClass q ((eqToIso (congrArg (fun k ↦ singularCohomology ℤ X (2 * k)) h)).hom a) =
      evenClass p a := by
  subst h
  rfl

/-- Elementary symmetric classes go to elementary symmetric polynomials. -/
theorem evenClass_elementarySymmetric (xs : List (singularCohomology ℤ X 2)) (k : ℕ) :
    evenClass k (singularCohomologyElementarySymmetric ℤ X xs k) =
      (Multiset.map (evenClass 1) (xs : Multiset (singularCohomology ℤ X 2))).esymm k := by
  have hcons (a : SingularEvenCohomology ℂ X) (s : Multiset (SingularEvenCohomology ℂ X)) (k : ℕ) :
      (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
    simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]
  have hzero (s : Multiset (SingularEvenCohomology ℂ X)) : s.esymm 0 = 1 := by
    simp [Multiset.esymm]
  induction xs generalizing k with
  | nil =>
    cases k with
    | zero => exact evenClass_one.trans (hzero _).symm
    | succ k =>
      have h0 : evenClass (X := X) (k + 1) 0 = 0 := by
        have h := evenClass_add (X := X) (k + 1) 0 0
        rw [add_zero] at h
        exact left_eq_add.mp h
      refine h0.trans ?_
      simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a xs ih =>
    cases k with
    | zero => exact evenClass_one.trans (hzero _).symm
    | succ k =>
      change evenClass (k + 1) (_ + _) = _
      rw [evenClass_add, evenClass_transport (Nat.add_comm 1 k), evenClass_cup, ih, ih]
      exact (hcons _ _ k).symm

theorem evenClass_pullback {Y : Type} [TopologicalSpace Y] (f : C(Y, X)) (k : ℕ)
    (a : singularCohomology ℤ X (2 * k)) : singularEvenCohomologyPullback ℂ f (evenClass k a) =
      evenClass k (singularCohomologyPullback ℤ f (2 * k) a) := by
  rw [evenClass, singularEvenCohomologyPullback_of, evenClass, complexClass_pullback]

end Coefficients

/-- Newton's identity for a finite family in a commutative ring. -/
theorem newton_identity {S : Type*} [CommRing S] {r : ℕ} (x : Fin r → S) (k : ℕ) :
    (k : S) * (Multiset.map x univ.val).esymm k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * (Multiset.map x univ.val).esymm a.1 * ∑ i, x i ^ a.2 := by
  have h := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum (Fin r) ℤ k)
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum, MvPolynomial.aeval_X] at h
  exact h

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {r : ℕ} {F M : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {E : M → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, NormedSpace ℂ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
  [FiberBundle (EuclideanSpace ℂ (Fin r)) E] [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
  (ι : BundleEmbedding (r := r) E V)

attribute [local instance] hermitianFlagTopology

/-- A smooth projection onto an embedded bundle. -/
structure IsProjectionOnto (g : C^∞⟮𝓘(ℝ, F), M; 𝓘(ℝ, End V), End V⟯) : Prop where
  /-- The projection fixes the vectors of the bundle. -/
  apply_toLinear : ∀ x (w : E x), g x (ι.toLinear x w) = ι.toLinear x w
  /-- The values of the projection lie in the bundle. -/
  mem_range : ∀ x (v : V), ∃ w : E x, g x v = ι.toLinear x w

variable {ι} {g : C^∞⟮𝓘(ℝ, F), M; 𝓘(ℝ, End V), End V⟯} (hg : IsProjectionOnto ι g)

include hg in
omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ F] [IsManifold 𝓘(ℝ, F) ∞ M] [T2Space M]
  [SigmaCompactSpace M] [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
  [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E] in
theorem IsProjectionOnto.mul_self (x : M) : g x * g x = g x := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  obtain ⟨w, hw⟩ := hg.mem_range x v
  change g x (g x v) = g x v
  rw [hw, hg.apply_toLinear]

/-- On the flag bundle the trace class is a power sum of first Chern classes. -/
theorem pullback_powerClass (hV : 2 ≤ Module.finrank ℂ V) (k : ℕ) :
    singularEvenCohomologyPullback ℂ (hermitianFlagProjection r E ι.metric)
        (powerClass g hg.mul_self (k + 1)) =
      ∑ i, evenClass 1 (flagChernRoot r E ι.metric i) ^ (k + 1) := by
  let ρ := hermitianFlagProjection r E ι.metric
  let G : C(ι.Flags, End V) := ⟨fun y ↦ g (ρ y), g.contMDiff.continuous.comp ρ.continuous⟩
  let u : C(ι.Flags, End V) := ⟨fun y ↦ ∑ i, (flagPoint ι i y).val, continuous_finsetSum _
    fun i _ ↦ continuous_subtypeVal.comp (continuous_flagPoint ι i)⟩
  have hu (y : ι.Flags) (v : V) : u y (u y v) = u y v := by
    obtain ⟨w, hw⟩ := sum_flagPoint_mem ι y v
    change (∑ i, (flagPoint ι i y).val) ((∑ i, (flagPoint ι i y).val) v) =
      (∑ i, (flagPoint ι i y).val) v
    rw [hw, sum_flagPoint_apply]
  have h₁ (y : ι.Flags) : G y * u y = u y := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨w, hw⟩ := sum_flagPoint_mem ι y v
    change g y.1 ((∑ i, (flagPoint ι i y).val) v) = (∑ i, (flagPoint ι i y).val) v
    rw [hw, hg.apply_toLinear]
  have h₂ (y : ι.Flags) : u y * G y = G y := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    obtain ⟨w, hw⟩ := hg.mem_range y.1 v
    change (∑ i, (flagPoint ι i y).val) (g y.1 v) = g y.1 v
    rw [hw, sum_flagPoint_apply]
  have hl := pullback_universalPower_lines hV (fun i ↦ flagLineMap ι i)
    (fun i j hij y ↦ flagPoint_mul ι i j hij y) u
      (fun y ↦ ContinuousLinearMap.ext (hu y)) (fun _ ↦ rfl) k
  have he := pullback_universalPower_eq G u (fun y ↦ hg.mul_self (ρ y))
    (fun y ↦ ContinuousLinearMap.ext (hu y)) h₁ h₂ (k + 1)
  have hc : (idempotentMap ⟨g, g.contMDiff.continuous⟩ hg.mul_self).comp ρ =
      idempotentMap G fun y ↦ hg.mul_self (ρ y) := rfl
  rw [powerClass_eq_pullback, universalPower, powerClass, evenPullback_comp, hc]
  refine (he.trans hl).trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [flagChernRoot_eq]
  rfl

/-- The image of the topological Chern class in even cohomology with complex coefficients.
The class `chernClass` is defined with a metric but does not depend on it, by
`chernClass_metric_independent`. -/
def complexChern (h : letI := modelTopology (EuclideanSpace ℂ (Fin r)) E
    ContinuousHermitianMetric E) (k : ℕ) : SingularEvenCohomology ℂ M :=
  evenClass k (chernClass r E h k)

omit [FiniteDimensional ℂ V] [T2Space M] [SigmaCompactSpace M] in
/-- The pullback to the flag bundle is injective on even cohomology. -/
theorem evenPullback_flag_injective : Function.Injective (singularEvenCohomologyPullback ℂ
    (hermitianFlagProjection r E ι.metric)) := by
  classical
  intro a b h
  refine DirectSum.ext_component ℂ fun k ↦ ?_
  refine hermitianFlagProjection_cohomology_injective ℂ r E ι.metric (2 * k) ?_
  have hk := congrArg (singularEvenCohomologyComponent ℂ _ k) h
  rwa [singularEvenCohomologyComponent_pullback, singularEvenCohomologyComponent_pullback] at hk

omit [FiniteDimensional ℂ V] [T2Space M] [SigmaCompactSpace M] in
/-- On the flag bundle the Chern classes are the elementary symmetric functions of the roots. -/
theorem pullback_complexChern (k : ℕ) :
    singularEvenCohomologyPullback ℂ (hermitianFlagProjection r E ι.metric)
      (complexChern (E := E) ι.metric k) =
        (Multiset.map (fun i ↦ evenClass 1 (flagChernRoot r E ι.metric i)) univ.val).esymm k := by
  rw [complexChern, evenClass_pullback, chernClass_flag_pullback, evenClass_elementarySymmetric]
  congr 1
  rw [← Fin.univ_val_map, Multiset.map_map]
  rfl

/-- **Newton's identities between the Chern classes and the trace classes**:
`k cₖ = (-1)^(k+1) ∑ (-1)^a c_a s_b`, where `a + b = k`, `a < k`, and `s_b` is the class of
`(i/2π)^b tr (p F^b)`. -/
theorem newton_chern_powerClass (hV : 2 ≤ Module.finrank ℂ V) (k : ℕ) :
    (k : SingularEvenCohomology ℂ M) * complexChern ι.metric k = (-1) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * complexChern ι.metric a.1 * powerClass g hg.mul_self a.2 := by
  apply evenPullback_flag_injective (ι := ι)
  have hn := newton_identity (fun i ↦ evenClass 1 (flagChernRoot r E ι.metric i)) k
  rw [map_mul, map_natCast, pullback_complexChern, hn, map_mul, map_pow, map_neg, map_one, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  obtain ⟨ha, hk⟩ := Finset.mem_filter.mp ha
  obtain ⟨j, hj⟩ : ∃ j, a.2 = j + 1 := ⟨a.2 - 1, by
    have := Finset.mem_antidiagonal.mp ha
    omega⟩
  rw [map_mul, map_mul, map_pow, map_neg, map_one, pullback_complexChern, hj,
    pullback_powerClass hg hV]

end IndexInterop.ChernWeil
