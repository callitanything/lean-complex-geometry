module

public import ComplexGeometry.Manifold.Hermitian.Lefschetz
public import ComplexGeometry.Manifold.Hermitian.Hodge
import ComplexGeometry.Manifold.Topology.ComplexDuality
import ComplexGeometry.Topology.Betti.BettiDuality
public import ComplexGeometry.Algebra.LinearMap.LefschetzOperator
public import ComplexGeometry.Topology.Cohomology.DeRhamCup.ClassProduct
import ComplexGeometry.Sheaf.Comparison.ANNS.SmoothForm.Wedge

/-!
# The hard Lefschetz theorem

Let `X` be a compact Kähler manifold of dimension `n` with Kähler class `κ` in `H^2(X, ℂ)`. For
`k ≤ n` the product with `κ ^ (n - k)` is an isomorphism from `H^k(X, ℂ)` to `H^{2n-k}(X, ℂ)`, and
`H^k(X, ℂ)` is the direct sum of the images of the primitive classes under powers of `κ`.

Multiplication by an arbitrary degree-two class only uses the assumptions of
`complexDeRhamProduct`, including Hausdorffness and σ-compactness. That product
uses a manifold and model in `Type` for the comparison with singular cohomology.
The hard Lefschetz theorem below uses compactness and a Kähler metric.
-/

public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace ComplexGeometry
open FormComparison ComplexGeometry.Singular Module
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

section Product

variable [SigmaCompactSpace M] [T2Space M]

/-- On a σ-compact Hausdorff complex manifold with finite-dimensional chart model, multiply
a complex de Rham class on the right by the degree-two class `c`. -/
@[expose] def classLefschetz (c : ComplexDeRham E M 2) (k : ℕ) :
    ComplexDeRham E M k →ₗ[ℂ] ComplexDeRham E M (k + 2) :=
  (complexDeRhamProduct E M k 2).flip c

/-- The value of the Lefschetz operator on a σ-compact Hausdorff complex manifold
is the product with `c` on the right. -/
theorem classLefschetz_apply (c : ComplexDeRham E M 2) {k : ℕ} (a : ComplexDeRham E M k) :
    classLefschetz c k a = complexDeRhamProduct E M k 2 a c := rfl

end Product

variable [CompactSpace M] [T2Space M]

namespace HermitianMetric

variable {g : HermitianMetric E M} (hg : g.IsKahler)

local notation "𝐞" => modelCoordinates E
local notation "𝐧" => Module.finrank ℂ E

omit [CompactSpace M] [T2Space M] in
-- Instance search does not find this group structure through the definition of smooth forms.
instance (k : ℕ) : AddCommGroup (g.harmonic k) := Submodule.addCommGroup (g.harmonic k)

/-- The Kähler class, the class of the fundamental form of a Kähler metric. -/
@[expose] def IsKahler.kahlerClass : ComplexDeRham E M 2 := deRhamClass E M 2 hg.closedForm

omit [CompactSpace M] [T2Space M] in
variable (g) in
/-- The class of a harmonic form. -/
@[expose] def harmonicClass (k : ℕ) : g.harmonic k →ₗ[ℂ] ComplexDeRham E M k where
  toFun η := deRhamClass E M k ⟨η.val, g.harmonic_le_closed η.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

include hg

/-- On a compact Kähler manifold a closed form is a harmonic form plus an exact form. -/
theorem exists_harmonic_of_closed {k : ℕ} {φ : TauCeti.SmoothForm 𝓘(ℝ, E) M ℂ k}
    (hφ : φ ∈ complexClosedForms E M k) :
    ∃ η ∈ g.harmonic k, φ - η ∈ complexExactForms E M k := by
  cases k with
  | zero => exact ⟨φ, hφ, by rw [sub_self]; exact Submodule.zero_mem _⟩
  | succ k =>
    obtain ⟨η, hη, α, β, h⟩ := exists_harmonic_decomposition hg φ
    refine ⟨η, hη, α, ?_⟩
    rw [closed_decomposition hφ (g.harmonic_le_closed hη) h, add_sub_cancel_left]

/-- On a compact Kähler manifold every class has exactly one harmonic representative. -/
theorem harmonicClass_bijective (k : ℕ) : Function.Bijective (g.harmonicClass k) := by
  constructor
  · refine (injective_iff_map_eq_zero (g.harmonicClass k)).mpr fun η h ↦ ?_
    have h₁ : η.val ∈ complexExactForms E M k := deRhamClass_eq_zero_iff.mp h
    exact Subtype.ext (g.eq_zero_of_harmonic_exact η.property h₁)
  · intro a
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨η, hη, h⟩ := exists_harmonic_of_closed hg φ.property
    have h₁ : deRhamClass E M k φ = deRhamClass E M k ⟨η, g.harmonic_le_closed hη⟩ :=
      deRhamClass_eq_iff.mpr h
    exact ⟨⟨η, hη⟩, h₁.symm⟩

/-- Harmonic forms and de Rham classes on a compact Kähler manifold. -/
@[expose] def harmonicEquiv (k : ℕ) : g.harmonic k ≃ₗ[ℂ] ComplexDeRham E M k :=
  LinearEquiv.ofBijective _ (harmonicClass_bijective hg k)

/-- The operator `L` on harmonic forms is the product with the Kähler class. -/
theorem harmonicEquiv_lefschetz {k : ℕ} (η : g.harmonic k) :
    harmonicEquiv hg (k + 2) ⟨g.lefschetz η.val, lefschetz_mem_harmonic hg η.property⟩ =
      classLefschetz hg.kahlerClass k (harmonicEquiv hg k η) := by
  refine Eq.trans ?_ (complexDeRhamProduct_mk
    ⟨η.val, g.harmonic_le_closed η.property⟩ hg.closedForm).symm
  exact congrArg (deRhamClass E M (k + 2)) (Subtype.ext (g.lefschetz_eq_wedge η.val))

/-- The adjoint `Λ` on harmonic forms. -/
@[expose] def harmonicAdjoint (k : ℕ) : g.harmonic (k + 2) →ₗ[ℂ] g.harmonic k where
  toFun η := ⟨g.lefschetzAdjoint η.val, lefschetzAdjoint_mem_harmonic hg η.property⟩
  map_add' η η' := Subtype.ext (LinearMap.map_add _ η.val η'.val)
  map_smul' c η := Subtype.ext (LinearMap.map_smul _ c η.val)

/-- The adjoint `Λ` on cohomology, through harmonic representatives. -/
@[expose] def classAdjoint (k : ℕ) : ComplexDeRham E M (k + 2) →ₗ[ℂ] ComplexDeRham E M k :=
  (harmonicEquiv hg k).toLinearMap ∘ₗ
    harmonicAdjoint hg k ∘ₗ
      (harmonicEquiv hg (k + 2)).symm.toLinearMap

/-- The Lefschetz commutator on cohomology. -/
theorem class_commutator (k : ℕ) (a : ComplexDeRham E M k) :
    classAdjoint hg k (classLefschetz hg.kahlerClass k a) =
      Lefschetz.raiseLower (classLefschetz hg.kahlerClass) (classAdjoint hg) k a +
        ((𝐧 : ℂ) - k) • a := by
  obtain ⟨η, rfl⟩ := (harmonicEquiv hg k).surjective a
  have h₀ {k : ℕ} (η : g.harmonic (k + 2)) : classAdjoint hg k (harmonicEquiv hg (k + 2) η) =
      harmonicEquiv hg k ⟨g.lefschetzAdjoint η.val,
        lefschetzAdjoint_mem_harmonic hg η.property⟩ := by
    change harmonicEquiv hg k (harmonicAdjoint hg k ((harmonicEquiv hg (k + 2)).symm _)) = _
    rw [LinearEquiv.symm_apply_apply]
    rfl
  rw [← harmonicEquiv_lefschetz, h₀, ← LinearEquiv.map_smul]
  rcases k with _ | _ | k
  · refine Eq.trans ?_ (zero_add _).symm
    exact congrArg _ (Subtype.ext (g.lefschetz_commutator_low (by omega) η.val))
  · refine Eq.trans ?_ (zero_add _).symm
    exact congrArg _ (Subtype.ext (g.lefschetz_commutator_low (by omega) η.val))
  · change _ = classLefschetz hg.kahlerClass k (classAdjoint hg k _) + _
    rw [h₀, ← harmonicEquiv_lefschetz, ← LinearEquiv.map_add]
    exact congrArg _ (Subtype.ext (sub_eq_iff_eq_add'.mp (g.lefschetz_commutator η.val)))

end HermitianMetric

open HermitianMetric

variable {g : HermitianMetric E M} (hg : g.IsKahler)

/-- The product of classes in `H^{p,q}` and `H^{p',q'}` is in `H^{p+p',q+q'}`. -/
theorem complexDeRhamProduct_mem_hodgePiece {p q p' q' k l : ℕ} (h : p + q = k) (h' : p' + q' = l)
    {a : ComplexDeRham E M k} {b : ComplexDeRham E M l} (ha : a ∈ hodgePiece E M k p q)
    (hb : b ∈ hodgePiece E M l p' q') :
    complexDeRhamProduct E M k l a b ∈ hodgePiece E M (k + l) (p + p') (q + q') := by
  obtain ⟨φ, hφ, rfl⟩ := (mem_hodgePiece h).mp ha
  obtain ⟨ψ, hψ, rfl⟩ := (mem_hodgePiece h').mp hb
  exact (mem_hodgePiece (by omega)).mpr ⟨complexClosedWedge φ ψ, isOfType_wedgeWith hφ hψ,
    (complexDeRhamProduct_mk φ ψ).symm⟩

omit [CompactSpace M] [T2Space M] in
/-- The Kähler class has type `(1, 1)`. -/
theorem kahlerClass_mem_hodgePiece : hg.kahlerClass ∈ hodgePiece E M 2 1 1 := by
  have h : hg.closedForm.val.IsOfType
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1 :=
    g.isOfType_complexFundamentalForm
  exact (mem_hodgePiece (a := hg.kahlerClass) (by norm_num)).mpr ⟨hg.closedForm, h, rfl⟩

/-- On a compact Hausdorff Kähler manifold, the product with the Kähler class sends `H^{p,q}` to
`H^{p+1,q+1}`. -/
theorem classLefschetz_mem_hodgePiece {p q k : ℕ} (h : p + q = k) {a : ComplexDeRham E M k}
    (ha : a ∈ hodgePiece E M k p q) :
    classLefschetz hg.kahlerClass k a ∈ hodgePiece E M (k + 2) (p + 1) (q + 1) := by
  rw [classLefschetz_apply]
  exact complexDeRhamProduct_mem_hodgePiece (p' := 1) (q' := 1) h (by norm_num) ha
    (kahlerClass_mem_hodgePiece hg)

omit [CompactSpace M] [T2Space M] in
/-- Complex de Rham classes vanish above the real dimension. -/
theorem subsingleton_complexDeRham {k : ℕ} (hk : 2 * finrank ℂ E < k) :
    Subsingleton (ComplexDeRham E M k) := by
  refine subsingleton_of_forall_eq 0 fun a ↦ ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h : φ = 0 := Subtype.ext (TauCeti.SmoothForm.eq_zero_of_finrank_lt
    (by rwa [finrank_real_of_complex]) φ.val)
  rw [h]
  rfl

include hg

omit hg in
/-- On a compact complex manifold of dimension `n` the dimensions in degrees `k`
and `2 * n - k` agree. -/
theorem finrank_complexDeRham_dual {k l : ℕ} (h : k + l = 2 * finrank ℂ E) :
    finrank ℂ (ComplexDeRham E M k) = finrank ℂ (ComplexDeRham E M l) := by
  rw [finrank_complexDeRham_eq_finrank_integralHomology (E := E) (M := M),
    finrank_complexDeRham_eq_finrank_integralHomology (E := E) (M := M)]
  rcases hn : finrank ℂ E with _ | r
  · rw [show k = 0 by omega, show l = 0 by omega]
  · rw [← bettiNumber_toNat, ← bettiNumber_toNat, bettiNumber_dual
      (complexFundamentalOrientation M hn) (real_dimension_of_complex hn)
      (p := k) (q := l) (by omega)]

/-- Powers of the Kähler class are injective below the middle degree. -/
theorem lefschetz_injective {k r : ℕ} (h : k + r ≤ finrank ℂ E) :
    Function.Injective (Lefschetz.iterate (classLefschetz hg.kahlerClass) k r) := by
  exact Lefschetz.iterate_injective (class_commutator hg) k r h

/-- **The hard Lefschetz theorem.** On a compact Hausdorff Kähler manifold of dimension `n` with
Kähler class `κ`, for `k ≤ n` the product with `κ ^ (n - k)` is bijective from degree `k` to degree
`2 * n - k`. The target degree is written `k + 2 * (n - k)`. -/
theorem hard_lefschetz {k : ℕ} (hk : k ≤ finrank ℂ E) : Function.Bijective
    (Lefschetz.iterate (classLefschetz hg.kahlerClass) k (finrank ℂ E - k)) := by
  have hi := lefschetz_injective hg (k := k) (r := finrank ℂ E - k) (by omega)
  have := finite_complexDeRham E M k
  have := finite_complexDeRham E M (k + 2 * (finrank ℂ E - k))
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (finrank_complexDeRham_dual (E := E) (M := M) (by omega))).mp hi⟩

/-- **The Lefschetz decomposition.** For `k ≤ n` the cohomology of degree `k` is the direct sum of
the images of the primitive classes of degrees `k - 2 * i` under the powers `κ ^ i`. -/
theorem lefschetz_decomposition {k : ℕ} (hk : k ≤ finrank ℂ E) : DirectSum.IsInternal
    (Lefschetz.primitivePiece (classLefschetz hg.kahlerClass) (finrank ℂ E) k) :=
  Lefschetz.isInternal_primitivePiece (fun _ ↦ hard_lefschetz hg)
    (fun _ ↦ subsingleton_complexDeRham) k hk

end ComplexGeometry
