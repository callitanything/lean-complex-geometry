module

import ComplexGeometry.Surface.LinePair.Modification.LargeSquare
public import ComplexGeometry.Manifold.Meromorphic.AlgebraicDimension
public import ComplexGeometry.Surface.LinePair.Modification.Frame
import ComplexGeometry.Surface.LinePair.Frame.SquareFrame
import ComplexGeometry.Surface.Adjunction.SurfaceEulerDifference

/-!
# The obstruction to comparing squares
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
open ComplexGeometry ComplexGeometry.PointBlowup ComplexGeometry.LineCocycle Module

open Bundle
open scoped Bundle
namespace ComplexGeometry.SurfaceAnalysis
universe u
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι : Type u} (L : LineCocycle E X ι)
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 260000
set_option backward.isDefEq.respectTransparency false

attribute [local instance low] VectorBundleCore.moduleFiberRestrictScalars
attribute [local instance] VectorBundleCore.scalarTowerFiberRestrictScalars

attribute [local instance] realPair diffPair
local notation "𝒯" => ModelWithCorners.prod 𝓘(ℝ,E) 𝓘(ℝ,ℂ × ℂ)

variable [ConnectedSpace X] (h : finrank ℂ E = 2)

theorem square_comparison_obstruction (ha : algebraicDimension E X = 0)
    (hs : 0 < L.intersectionNumber h L) :
    (∃ D : LineCocycle E X ι, 0 < D.intersectionNumber h D ∧
      (finrank ℂ (D.cohomology 2) ≠ finrank ℂ (D.homLine (canonicalLine E X)).sections ∨
        ∃ q : ℕ, 2 < q ∧ Nontrivial (D.cohomology q))) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : T2Space Y) (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : CompactSpace Y) (_ : ConnectedSpace Y)
      (p : Y → X) (κ : Type u) (B : LineCocycle E Y κ),
      IsModificationOffFinite E p ∧ structureEulerChar E Y = structureEulerChar E X ∧
      B.intersectionNumber h B = 0 ∧ HasPairFrame B ∧
      B.holomorphicEulerChar + (B.power (-1)).holomorphicEulerChar <
        2 * structureEulerChar E Y := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hno
  have hu (D : LineCocycle E X ι) (hd : 0 < D.intersectionNumber h D) :
      D.holomorphicEulerChar ≤ 1 := by
    apply positive_euler_le_one D h ha hd
    · exact of_not_not (fun hne ↦ hno ⟨D,hd,.inl hne⟩)
    · intro q hq
      rcases subsingleton_or_nontrivial (D.cohomology q) with ht|ht
      · exact ht
      · exact False.elim (hno ⟨D,hd,.inr ⟨q,hq,ht⟩⟩)
  obtain ⟨n,_,hn,hlarge⟩ := exists_large_square L h hs
  have hu' := hu (L.power n) hn
  have hv := hu ((L.power n).power (-1)) (by
    simpa only [intersectionNumber_power_left (m := -1),intersectionNumber_power_right (m := -1),
      neg_one_mul,neg_neg] using hn)
  obtain ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,ho,hz,hf,h1,h2⟩ :=
    exists_framed_modification (L.power n) h hn.le
  exact ⟨Y,t,c,t₂,hm,hc,hconn,p,κ,B,hp,ho,hz,hf,by omega⟩

end ComplexGeometry.SurfaceAnalysis
