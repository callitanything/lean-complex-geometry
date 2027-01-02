module

public import ComplexGeometryHRR.ActualCoefficient
public import ComplexGeometryHRR.CharacterLow
public import ComplexGeometryHRR.CoefficientSheafIso
public import ComplexGeometryHRR.ToddSeries
public import ANNS.ChapterIII.BundleHolSections

@[expose] public section

/-!
# Chern classes of holomorphic bundles

The rational Chern classes of a holomorphic bundle and the Chern character of a class in
K-theory, in the ring of even cohomology.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open scoped Bundle

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (TotalSpace (H r) V)] (P : HolBundle.Presentation A V r)

/-- The rational Chern class of weight `k` of a holomorphic bundle, in the ring of even
cohomology. By `bundleChern_eq` it does not depend on the metric used to define it. -/
def bundleChern (k : ℕ) : SingularEvenCohomology ℚ X :=
  letI := modelTopology (H r) V
  letI := coefficient_finite P
  evenChern V (nonempty_continuousHermitianMetric V).some k

/-- The Chern classes can be computed with any Hermitian metric. -/
theorem bundleChern_eq (h : letI := modelTopology (H r) V; ContinuousHermitianMetric V) (k : ℕ) :
    letI := modelTopology (H r) V
    letI := coefficient_finite P
    bundleChern P k = evenChern V h k := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  exact congrArg (fun c ↦ singularEvenCohomologyOf ℚ X k
    (singularCohomologyRationalization X (2 * k) c))
      (globalChernClass_metric_independent V _ h k)

/-- Bundles with isomorphic sheaves of sections have the same Chern classes. -/
theorem bundleChern_eq_of_sheafIso {s : ℕ} {W : X → Type} [∀ x, AddCommGroup (W x)]
    [∀ x, Module ℂ (W x)] [TopologicalSpace (TotalSpace (H s) W)]
    (Q : HolBundle.Presentation A W s) (d : P.sheaf ≅ Q.sheaf) (k : ℕ) :
    bundleChern P k = bundleChern Q k := by
  let := modelTopology (H r) V
  let := modelTopology (H s) W
  let := coefficient_finite P
  let := coefficient_finite Q
  exact congrArg (fun c ↦ singularEvenCohomologyOf ℚ X k
    (singularCohomologyRationalization X (2 * k) c))
      (globalChernClass_eq_of_iso V _ W _ (coefficientIso P Q ((P.isoEquiv Q) d)) k)

/-- The Chern character of weight `k`, in degree `2k`, of a class in K-theory. -/
def classCharacter (u : ComplexKZero X) (k : ℕ) : SingularEvenCohomology ℚ X :=
  singularEvenCohomologyOf ℚ X k (chernCharacterKZeroComponent X k u)

/-- The Chern character of a product in K-theory, in the ring of even cohomology. -/
theorem classCharacter_mul (u v : ComplexKZero X) (k : ℕ) :
    classCharacter (u * v) k =
      ∑ i ∈ Finset.antidiagonal k, classCharacter u i.1 * classCharacter v i.2 := by
  unfold classCharacter
  rw [chernCharacterKZeroComponent_mul]
  exact singularEvenCohomologyOf_cupSeries (fun i ↦ chernCharacterKZeroComponent X i u)
    (fun i ↦ chernCharacterKZeroComponent X i v) k

/-- The Chern character of a holomorphic bundle in weights zero to three, in terms of its rank
and Chern classes, with denominators cleared. -/
theorem classCharacter_bundle :
    classCharacter (coefficient_class P) 0 = r ∧
      classCharacter (coefficient_class P) 1 = bundleChern P 1 ∧
      2 * classCharacter (coefficient_class P) 2 =
        bundleChern P 1 ^ 2 - 2 * bundleChern P 2 ∧
      6 * classCharacter (coefficient_class P) 3 = bundleChern P 1 ^ 3 -
        3 * bundleChern P 1 * bundleChern P 2 + 3 * bundleChern P 3 := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  let h := (nonempty_continuousHermitianMetric V).some
  have hr := coefficient_rank P
  have hk (k : ℕ) : classCharacter (coefficient_class P) k = evenCharacter V h k :=
    congrArg (singularEvenCohomologyOf ℚ X k) (chernCharacterKZeroComponent_bundle V h k)
  rw [hk, hk, hk, hk]
  exact ⟨evenCharacter_zero V h r hr, evenCharacter_one V h r hr,
    two_mul_evenCharacter_two V h r hr, six_mul_evenCharacter_three V h r hr⟩

/-- Chern classes above the rank vanish. -/
theorem bundleChern_eq_zero {k : ℕ} (hk : r < k) : bundleChern P k = 0 := by
  let := modelTopology (H r) V
  let := coefficient_finite P
  exact evenChern_eq_zero V _ r (coefficient_rank P) hk

end IndexInterop
