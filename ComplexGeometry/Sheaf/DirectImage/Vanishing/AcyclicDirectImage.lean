module

public import ComplexGeometry.Sheaf.DirectImage.DirectImageResolution
public import ComplexGeometry.Sheaf.Cohomology.DegreeOne.FirstPushforwardComparison
public import ComplexGeometry.Sheaf.Cohomology.Euler.ModuleEulerChar
public import ComplexGeometry.Sheaf.Cohomology.CohomologyShift
public import ComplexGeometry.Sheaf.Cohomology.InjectiveAcyclic

/-!
# Leray comparison for acyclic direct images of analytic modules
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Opposite

variable {E F : Type*} {M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  {p : M → N} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {A B : SheafOfModules.{0} (holomorphicStructureSheaf E M)}

open Oka Oka.AnalyticSheaf Oka.Grauert Oka.Transfer Oka.Grauert.Resolution

variable (J : InjectiveResolution A)
variable (hz : ∀ n : ℕ, IsZero (higherDirectImage hp A (n+1)))

/-- Dimension shifting on all the syzygies of a single injective resolution. -/
def syzygyPushforwardEquiv : ∀ n k : ℕ,
    moduleCohomology (syz J k) (n+1) ≃ₗ[ℂ]
      moduleCohomology ((holomorphicPushforward hp).obj (syz J k)) (n+1)
  | 0,k =>
    letI : CategoryTheory.Injective (row J k).X₂ :=
      inferInstanceAs (CategoryTheory.Injective (term J k))
    firstPushforwardEquiv hp (row_exact J k) (shortExact_pushforward_row hp J k (hz k))
  | n+1,k =>
    (moduleCohomologyShift (row_exact J k)
      (subsingleton_moduleCohomology_of_injective (term J k)) n).symm.trans
      ((syzygyPushforwardEquiv n (k+1)).trans
        (moduleCohomologyShift (shortExact_pushforward_row hp J k (hz k))
          (subsingleton_moduleCohomology_pushforward_of_injective hp (term J k)) n))

variable (A) in
/-- No separation, compactness, or coherence is needed once acyclicity is known. -/
def acyclicDirectImageEquiv : ∀ q : ℕ, moduleCohomology A q ≃ₗ[ℂ]
    moduleCohomology ((holomorphicPushforward hp).obj A) q
  | 0 => modulePushforwardZero hp A
  | n+1 => syzygyPushforwardEquiv hp (injectiveResolution A) hz n 0

include hz in
theorem moduleEulerChar_eq_of_acyclic :
    moduleEulerChar A = moduleEulerChar ((holomorphicPushforward hp).obj A) := by
  unfold moduleEulerChar
  congr 1
  funext q
  rw [(acyclicDirectImageEquiv hp A hz q).finrank_eq]

include hz in
theorem acyclicDirectImageEquiv_zero (x : moduleCohomology A 0) :
    moduleCohomologyZero ((holomorphicPushforward hp).obj A)
      (acyclicDirectImageEquiv hp A hz 0 x) = moduleCohomologyZero A x :=
  modulePushforwardZero_apply hp x



end ComplexGeometry
