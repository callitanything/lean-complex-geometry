module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.CommonFlatFrames
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
public import ComplexGeometry.Surface.Classification.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Common flat frames for two line bundles
-/

public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.LineClass
namespace ComplexGeometry
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι : Type*}

/-- Two lines have flat frames on a common cover controlled by one integral period. -/
theorem IsClassVII.exists_two_common_flat_frames (hVII : IsClassVII E X)
    (hb : bettiNumber X 2 = 0) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1)
      (U : X → Opens X) (_ : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
      (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
      (m : ℕ), 0 < m ∧ kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz) = b ∧
      integralHolomorphicClass E X 1 b ≠ 0 ∧
      ∀ L₁ L₂ : LineCocycle E X ι, ∃ (c₁ c₂ : ℂ)
        (D₁ : IntegralFlatFrames L₁ U z m) (D₂ : IntegralFlatFrames L₂ U z m),
          D₁.cover = D₂.cover ∧
          D₁.multiplier = Complex.exp ((-c₁ * period) / (m : ℂ)) ∧
          D₂.multiplier = Complex.exp ((-c₂ * period) / (m : ℂ)) := by
  obtain ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,hall⟩ := hVII.exists_common_flat_frames (ι := ι) hb
  refine ⟨b,U,hU,hu,z,hz,m,hm,hrep,hn,?_⟩
  intro L₁ L₂
  obtain ⟨c₁,lam₁,V₁,hV₁,hVU₁,t₁,hlam₁,hlam₁0,ht₁,hh₁⟩ := hall L₁
  obtain ⟨c₂,lam₂,V₂,hV₂,hVU₂,t₂,hlam₂,hlam₂0,ht₂,hh₂⟩ := hall L₂
  let D₁ : IntegralFlatFrames L₁ U z m :=
    ⟨V₁,hV₁,hVU₁,t₁,ht₁,lam₁,hlam₁0,fun i j ↦ (hh₁ i j).1,fun i j ↦ (hh₁ i j).2⟩
  let D₂ : IntegralFlatFrames L₂ U z m :=
    ⟨V₂,hV₂,hVU₂,t₂,ht₂,lam₂,hlam₂0,fun i j ↦ (hh₂ i j).1,fun i j ↦ (hh₂ i j).2⟩
  let V : X → Opens X := fun i ↦ V₁ i ⊓ V₂ i
  have hV : ∀ i, i ∈ V i := fun i ↦ ⟨hV₁ i,hV₂ i⟩
  let D₁' := D₁.refine V (fun _ ↦ inf_le_left) hV
  let D₂' := D₂.refine V (fun _ ↦ inf_le_right) hV
  exact ⟨c₁,c₂,D₁',D₂',rfl,hlam₁,hlam₂⟩

end ComplexGeometry
