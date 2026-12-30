module

public import ComplexGeometryHRR.DolElliptic
public import ComplexGeometryHRR.IntrinsicBase

@[expose] public section

noncomputable section
namespace IndexInterop

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ComplexGeometry ComplexGeometry.DolCoordinates ComplexGeometry.FrechetOperator
open AtiyahSinger AtiyahSinger.ComplexBundle
open scoped ContDiff Manifold TensorProduct
attribute [local instance] t2Space_cotangent locallyCompactSpace_cotangent
  t2Space_fiberBundleTotal locallyCompactSpace_fiberBundleTotal

-- The core fiber is definitionally its Euclidean model. These local instances
-- retain the original addition, scalar action and topology on that fiber.
local instance coreNorm {B : Type} [TopologicalSpace B] {k : ℕ}
    (Z : VectorBundleCore ℂ B (Model k) B) (x : B) : NormedAddCommGroup (Z.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup (Model k))

local instance coreNormedSpace {B : Type} [TopologicalSpace B] {k : ℕ}
    (Z : VectorBundleCore ℂ B (Model k) B) (x : B) : NormedSpace ℂ (Z.Fiber x) :=
  inferInstanceAs (NormedSpace ℂ (Model k))

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric)
  {ke ko : ℕ}
  (ee : Model ke ≃L[ℂ] DolParityCoordinates.Model n r 0)
  (eo : Model ko ≃L[ℂ] DolParityCoordinates.Model n r 1)

local notation "Ev" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i) ee)
local notation "Od" => VectorBundleCore.Fiber (productCore b P 0 (fun i : Fin (n+1) ↦ evenDegree i + 1) eo)
local notation "W" => EuclideanSpace ℝ (Fin (n * 2))
local notation "T" => (TangentSpace 𝓘(ℝ, W) : X → Type)

/-- The class uses the same polynomial that acts on the values of smooth sections. -/
def dolbeault_class :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    CompactSupportKZero (CotangentTotalSpace (n := n * 2) (M := X)) := by
  letI := DolbeaultRealAtlas.charted b
  letI := DolbeaultRealAtlas.smooth b ∞
  letI := ChartedSpace.secondCountable_of_sigmaCompact W X
  letI := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  letI := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  exact polynomialClass (n := n * 2) (r := ke) (q := ko) (E := Ev) (F := Od) (m := 1)
    (differential b P g h 0 ee eo) (dolbeault_elliptic b P g h ee eo)

/-- The index of the section map with the same supported class. -/
theorem dolbeault_base_number :
    letI := DolbeaultRealAtlas.charted b
    letI := DolbeaultRealAtlas.smooth b ∞
    letI := ChartedSpace.secondCountable_of_sigmaCompact W X
    ∀ (O : HomologicalOrientation (n * 2) X)
      (G : SmoothTangentMetric (n := n * 2) (M := X))
      (hV : letI := complexificationTopology W T
        ContinuousHermitianMetric (fun x : X ↦ ℂ ⊗[ℝ] TangentSpace 𝓘(ℝ, W) x)),
      ((differential b P g h 0 ee eo).toLinearMap.index : ℚ) =
        (-1 : ℚ) ^ (n * 2 * (n * 2 + 1) / 2) * compactManifoldCohomologyIntegral O
          (baseIndexCharacteristicClass O G hV
            ((tangentCotangentKZeroEquiv G).symm (dolbeault_class b P g h ee eo))) := by
  let := DolbeaultRealAtlas.charted b
  let := DolbeaultRealAtlas.smooth b ∞
  let := ChartedSpace.secondCountable_of_sigmaCompact W X
  let := IndexInterop.SectionModel.externalBundle b P 0 _ ee
  let := IndexInterop.SectionModel.externalBundle b P 0 _ eo
  intro O G hV
  exact index_of_polynomial (n := n * 2) (r := ke) (q := ko) (E := Ev) (F := Od) (m := 1)
    O G hV (differential b P g h 0 ee eo) (dolbeault_elliptic b P g h ee eo)


end IndexInterop
