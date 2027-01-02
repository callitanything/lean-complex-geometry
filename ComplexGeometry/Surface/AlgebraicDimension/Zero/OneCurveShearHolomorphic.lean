module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveShearDeveloping
import ComplexGeometry.LineBundle.Section.Power.HolomorphicCover
public import TauCeti.Geometry.Manifold.Instances.NonzeroVectors
import ComplexGeometry.Manifold.Covering.Lift.LocalLift
import ComplexGeometry.Topology.Covering.Components.SimplyConnectedBase
import ComplexGeometry.Topology.PuncturedSpace.SimplyConnected
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PicardGroup

/-! # A holomorphic covering from the Čech developing map -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite Topology
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry

/-- The polynomial shear is a biholomorphic automorphism of ℂ². -/
def shearPairDiffeomorph (a : ℂˣ) (k : ℤ) (n : ℕ) :
    (ℂ × ℂ) ≃ₘ^∞⟮𝓘(ℂ,ℂ × ℂ),𝓘(ℂ,ℂ × ℂ)⟯ (ℂ × ℂ) where
  toFun v := ((a : ℂ) * v.1, (a : ℂ) ^ n * (v.2 + (k : ℂ) * v.1 ^ n))
  invFun v := (((a⁻¹ : ℂˣ) : ℂ) * v.1,
    ((a⁻¹ : ℂˣ) : ℂ) ^ n * (v.2 + (-k : ℂ) * v.1 ^ n))
  left_inv v := by
    apply Prod.ext
    · simp
    · simp only [Units.val_inv_eq_inv_val, mul_pow]
      field_simp [Units.ne_zero a]
      ring_nf
      rw [← mul_pow, mul_inv_cancel₀ (Units.ne_zero a), one_pow, one_mul]
  right_inv v := by
    apply Prod.ext
    · simp
    · simp only [Units.val_inv_eq_inv_val, mul_pow]
      field_simp [Units.ne_zero a]
      ring_nf
      rw [← mul_pow, mul_inv_cancel₀ (Units.ne_zero a), one_pow, one_mul]
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun v : ℂ × ℂ ↦ ((a : ℂ) * v.1, (a : ℂ) ^ n * (v.2 + (k : ℂ) * v.1 ^ n)))
    apply ContDiff.contMDiff
    exact (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_snd.add (contDiff_const.mul (contDiff_fst.pow n))))
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun v : ℂ × ℂ ↦ (((a⁻¹ : ℂˣ) : ℂ) * v.1,
        ((a⁻¹ : ℂˣ) : ℂ) ^ n * (v.2 + (-k : ℂ) * v.1 ^ n)))
    apply ContDiff.contMDiff
    exact (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_snd.add (contDiff_const.mul (contDiff_fst.pow n))))
end ComplexGeometry

namespace ComplexGeometry.LineCocycle.IntegralFlatFrames
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (s : F.sections) (n : ℕ) (hn : 0 < n)
  (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
  (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)

/-- On a fixed sheet the developed coordinate is holomorphically locally invertible. -/
theorem shearDevelopingChart_isLocalDiffeomorphAt (k : Basis (Fin 2) ℂ E)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0)
    (i : X) (g : PairMultiplierGroup D D) (x : D.cover i) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun x ↦ (D.shearDevelopingChart s n hn c hdisj i x g).val) x := by
  have h := D.primitiveCoordinates_isLocalDiffeomorphAt k s n c hc i x (hw x.val)
  have h' := h.comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    ((ContinuousLinearEquiv.finTwoArrow ℂ ℂ).toDiffeomorph.isLocalDiffeomorph _)
  have h'' := h'.comp 𝓘(ℂ,ℂ × ℂ) (ℂ × ℂ)
    ((shearPairDiffeomorph g.ofTopology.val.1
      (commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
        (Units.mk0 D.multiplier D.multiplier_ne_zero) m g.ofTopology) n).isLocalDiffeomorph _)
  convert h'' using 1
  funext y
  rfl

/-- A connected component of the multiplier covering is homeomorphic to ℂ² minus the origin. -/
theorem exists_shear_covering_component [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) :
    ∃ (a : (pairCocycle D D rfl).TotalSpace (F := PairMultiplierGroup D D))
      (e : PuncturedComplexPair ≃ₜ connectedComponent a),
      (fun x : connectedComponent a ↦ D.shearDevelopingMap s n hn c hdisj hm ha hc x.val) ∘ e = id ∧
      IsCoveringMap ((fun x : connectedComponent a ↦ (pairCocycle D D rfl).projection x.val) ∘ e) ∧
      Surjective ((fun x : connectedComponent a ↦ (pairCocycle D D rfl).projection x.val) ∘ e) := by
  let : SimplyConnectedSpace PuncturedComplexPair :=
    simplyConnectedSpace_punctured (E := ℂ × ℂ) (by simp [finrank_prod])
  let : LocallyPathConnectedSpace PuncturedComplexPair :=
    isOpen_compl_singleton.locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  let a := (pairCocycle D D rfl).chartLift (F := PairMultiplierGroup D D) x
    (⟨x,D.mem x⟩,(1 : PairMultiplierGroup D D))
  obtain ⟨e, he, hcover, hs⟩ := exists_covering_from_common_source
    (pairCocycle_isCoveringMap D D rfl)
    (D.shearDevelopingMap_isCoveringMap s n hn c hdisj hm ha hc k hw) a
  exact ⟨a,e,he,hcover,hs⟩
/-- The projection from the inverse developed component is holomorphically locally invertible. -/
theorem shearComponentProjection_isLocalDiffeomorph
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0)
    (a : (pairCocycle D D rfl).TotalSpace (F := PairMultiplierGroup D D))
    (e : PuncturedComplexPair ≃ₜ connectedComponent a)
    (he : (fun w : connectedComponent a ↦ D.shearDevelopingMap s n hn c hdisj hm ha hc w.val) ∘ e = id) :
    IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞
      (fun v : PuncturedComplexPair ↦ (pairCocycle D D rfl).projection (e v).val) := by
  intro v
  let C := pairCocycle D D rfl
  let w := (e v).val
  obtain ⟨⟨i,x,g⟩, hchart⟩ := C.gluingMap_surjective w
  change C.chartLift i (x,g) = w at hchart
  let H : D.cover i → ℂ × ℂ := fun x ↦ (D.shearDevelopingChart s n hn c hdisj i x g).val
  have hH : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ H x :=
    D.shearDevelopingChart_isLocalDiffeomorphAt s n hn c hdisj k hc hw i g x
  have hval : H x = v.val := by
    have hh := congrArg Subtype.val (congrFun he v)
    change (D.shearDevelopingMap s n hn c hdisj hm ha hc w).val = v.val at hh
    rw [← hchart, D.shearDevelopingMap_chart s n hn c hdisj hm ha hc i x g] at hh
    exact hh
  have hinv : hH.localInverse v.val = x := by
    rw [← hval]
    exact hH.localInverse_left_inv hH.localInverse_mem_target
  have h0 := puncturedPair_val_isLocalDiffeomorph v
  have h1 := h0.comp 𝓘(ℂ,E) (D.cover i) (by
    rw [← hval]
    exact hH.localInverse_isLocalDiffeomorphAt)
  have hinc : IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (Subtype.val : D.cover i → X) (hH.localInverse v.val) := by
    rw [hinv]
    exact isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) (D.cover i) x
  have h2 := h1.comp 𝓘(ℂ,E) X hinc
  apply localDiffeomorphAt_congr_models h2
  let chart : D.cover i → C.TotalSpace (F := PairMultiplierGroup D D) := fun y ↦ C.chartLift i (y,g)
  let B : Set (C.TotalSpace (F := PairMultiplierGroup D D)) := chart '' hH.localInverse.target
  have hB : IsOpen B :=
    (chartLift_fixed_isOpenEmbedding D D rfl i g).isOpenMap _ hH.localInverse.open_target
  have hwB : w ∈ B := ⟨x,hH.localInverse_mem_target,hchart⟩
  have hecont : Continuous (fun z : PuncturedComplexPair ↦ (e z).val) :=
    continuous_subtypeVal.comp e.continuous
  have hnear := hecont.continuousAt.preimage_mem_nhds (hB.mem_nhds hwB)
  filter_upwards [hnear] with z hz
  obtain ⟨y,hy,hyw⟩ := hz
  have hfz : D.shearDevelopingMap s n hn c hdisj hm ha hc (chart y) = z := by
    rw [hyw]
    exact congrFun he z
  have hfy : H y = z.val := by
    have hh := congrArg Subtype.val hfz
    change (D.shearDevelopingMap s n hn c hdisj hm ha hc (C.chartLift i (y,g))).val = z.val at hh
    rw [D.shearDevelopingMap_chart s n hn c hdisj hm ha hc i y g] at hh
    exact hh
  have hiy : hH.localInverse z.val = y := by
    rw [← hfy]
    exact hH.localInverse_left_inv hy
  change (hH.localInverse z.val).val = C.projection (e z).val
  change chart y = (e z).val at hyw
  rw [hiy, ← hyw]
  exact (C.chartLift_projection i (y,g)).symm

include hn hdisj in
/-- The surface has a surjective holomorphic covering by ℂ² minus the origin. -/
theorem exists_shear_puncturedPlane_holomorphic_cover [CompactSpace X] [T2Space X]
    [ConnectedSpace X] [LocallyPathConnectedSpace X]
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) :
    ∃ p : PuncturedComplexPair → X, IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,E) ∞ p := by
  obtain ⟨a,e,he,hcover,hs⟩ := D.exists_shear_covering_component s n hn c hdisj hm ha hc k hw
  exact ⟨_,hcover,hs,D.shearComponentProjection_isLocalDiffeomorph s n hn c hdisj hm ha hc k hw a e he⟩

end ComplexGeometry.LineCocycle.IntegralFlatFrames
