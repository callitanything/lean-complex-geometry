module
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveShearTransition
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveWedge
import ComplexGeometry.LineBundle.Section.Power.DevelopingMap
import ComplexGeometry.Topology.Covering.ProperDeveloping
import ComplexGeometry.Topology.Covering.Quotient.CoverSeparation
import ComplexGeometry.Topology.Map.LocalHomeomorphism.ProperCover
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-! # Developing Čech coordinates on the multiplier covering -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite Topology
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (s : F.sections) (n : ℕ) (hn : 0 < n)
  (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
  (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)

/-- A local Čech coordinate pair acted on by a fixed multiplier sheet. -/
def shearDevelopingChart (i : X) (x : D.cover i) (g : PairMultiplierGroup D D) : PuncturedComplexPair :=
  shearComplexPair g.ofTopology.val.1
    (commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 D.multiplier D.multiplier_ne_zero) m g.ofTopology) n hn
    (D.primitivePuncturedChart s n c hdisj i x)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The chart formula varies continuously in the base and discrete sheet. -/
theorem shearDevelopingChart_continuous (i : X) :
    Continuous (fun p : D.cover i × PairMultiplierGroup D D ↦
      D.shearDevelopingChart s n hn c hdisj i p.1 p.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro g
  change Continuous (shearComplexPair g.ofTopology.val.1
    (commonMultiplierDegree (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 D.multiplier D.multiplier_ne_zero) m g.ofTopology) n hn ∘
    D.primitivePuncturedChart s n c hdisj i)
  exact (shearComplexPair_continuous _ _ n hn).comp (D.primitivePuncturedChart_continuous s n c hdisj i)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The chart formulas agree on the multiplier quotient. -/
theorem shearDevelopingChart_compatible (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (i j : X) {x : X} (hi : x ∈ D.cover i) (hj : x ∈ D.cover j) (h : PairMultiplierGroup D D) :
    D.shearDevelopingChart s n hn c hdisj i ⟨x,hi⟩ ((pairCocycle D D rfl).transition i j x * h) =
      D.shearDevelopingChart s n hn c hdisj j ⟨x,hj⟩ h := by
  rw [pairCocycle_transition D D rfl i j hi hj]
  let q := pairedFrameTransition D D rfl i j ⟨x,hi,hj⟩
  let a := Units.mk0 D.multiplier D.multiplier_ne_zero
  have he : (WithTopology.toTopology ⊥ q * h).ofTopology = q * h.ofTopology := by rfl
  change shearComplexPair ((WithTopology.toTopology ⊥ q * h).ofTopology.val.1)
      (commonMultiplierDegree a a m (WithTopology.toTopology ⊥ q * h).ofTopology) n hn
      (D.primitivePuncturedChart s n c hdisj i ⟨x,hi⟩) = _
  rw [he,commonMultiplierDegree_mul a a hm ha]
  change shearComplexPair (q.val.1 * h.ofTopology.val.1)
    (commonMultiplierDegree a a m q + commonMultiplierDegree a a m h.ofTopology) n hn _ = _
  rw [mul_comm q.val.1 h.ofTopology.val.1, add_comm,
    ← shearComplexPair_comp]
  rw [D.primitivePuncturedChart_change s n hn c hm ha hdisj hc i j ⟨x,hi,hj⟩]
  rfl
/-- The local formulas define a continuous map on the disjoint union of charts. -/
def shearDevelopingRaw : C((pairCocycle D D rfl).ChartSpace
    (F := PairMultiplierGroup D D), PuncturedComplexPair) := ⟨
  fun a ↦ D.shearDevelopingChart s n hn c hdisj a.1 a.2.1 a.2.2,
  continuous_sigma (fun i ↦ D.shearDevelopingChart_continuous s n hn c hdisj i)⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The local maps agree on the gluing relation. -/
theorem shearDevelopingRaw_factors (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) :
    Function.FactorsThrough (D.shearDevelopingRaw s n hn c hdisj)
      ((pairCocycle D D rfl).gluingMap (F := PairMultiplierGroup D D)) := by
  intro a b hab
  have hr := ((pairCocycle D D rfl).gluingMap_eq_iff a b).mp hab
  rcases a with ⟨i, ⟨⟨x,hi⟩, h⟩⟩
  rcases b with ⟨j, ⟨⟨y,hj⟩, k⟩⟩
  change x = y ∧ h = (pairCocycle D D rfl).transition i j y • k at hr
  rcases hr with ⟨rfl, rfl⟩
  exact D.shearDevelopingChart_compatible s n hn c hdisj hm ha hc i j hi hj k

/-- The punctured developing map on the discrete multiplier covering. -/
def shearDevelopingMap (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) :
    C((pairCocycle D D rfl).TotalSpace (F := PairMultiplierGroup D D), PuncturedComplexPair) :=
  ((pairCocycle D D rfl).isQuotientMap_gluingMap (F := PairMultiplierGroup D D)).lift
    (D.shearDevelopingRaw s n hn c hdisj) (D.shearDevelopingRaw_factors s n hn c hdisj hm ha hc)

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- On each sheet the developed map is the shear of the local pair. -/
theorem shearDevelopingMap_chart (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (i : X) (x : D.cover i) (g : PairMultiplierGroup D D) :
    D.shearDevelopingMap s n hn c hdisj hm ha hc ((pairCocycle D D rfl).chartLift i (x,g)) =
      D.shearDevelopingChart s n hn c hdisj i x g := by
  have he := (pairCocycle D D rfl).isQuotientMap_gluingMap.lift_comp
    (D.shearDevelopingRaw s n hn c hdisj) (D.shearDevelopingRaw_factors s n hn c hdisj hm ha hc)
  exact congrArg (fun f : C((pairCocycle D D rfl).ChartSpace
    (F := PairMultiplierGroup D D), PuncturedComplexPair) ↦ f ⟨i,x,g⟩) he

/-- Each base coordinate chart is a local homeomorphism if the Čech Jacobian is nonzero. -/
theorem primitivePuncturedChart_isLocalHomeomorph (k : Basis (Fin 2) ℂ E)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) (i : X) :
    IsLocalHomeomorph (D.primitivePuncturedChart s n c hdisj i) := by
  have hc' : IsLocalHomeomorph (fun x : D.cover i ↦
      ![D.coefficient s i x,D.primitiveCoefficient n c i x]) := by
    have hd : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞
        (fun x : D.cover i ↦ ![D.coefficient s i x,D.primitiveCoefficient n c i x]) := by
      intro x
      exact D.primitiveCoordinates_isLocalDiffeomorphAt k s n c hc i x (hw x.val)
    exact hd.isLocalHomeomorph
  have hinc : IsLocalHomeomorph (Subtype.val : PuncturedComplexPair → ℂ × ℂ) :=
    isOpen_compl_singleton.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  apply IsLocalHomeomorph.of_comp (g := (Subtype.val : PuncturedComplexPair → ℂ × ℂ))
    _ hinc (D.primitivePuncturedChart_continuous s n c hdisj i)
  have h := (Homeomorph.finTwoArrow (X := ℂ)).isLocalHomeomorph.comp hc'
  convert h using 1
  funext x
  rfl

/-- Fixing a sheet preserves local homeomorphism of the base coordinates. -/
theorem shearDevelopingChart_isLocalHomeomorph (k : Basis (Fin 2) ℂ E)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0)
    (i : X) (g : PairMultiplierGroup D D) :
    IsLocalHomeomorph (fun x ↦ D.shearDevelopingChart s n hn c hdisj i x g) := by
  exact (shearComplexPairHomeomorph _ _ n hn).isLocalHomeomorph.comp
    (D.primitivePuncturedChart_isLocalHomeomorph s n c hdisj k hc hw i)

/-- The descended developing map is a local homeomorphism. -/
theorem shearDevelopingMap_isLocalHomeomorph (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) :
    IsLocalHomeomorph (D.shearDevelopingMap s n hn c hdisj hm ha hc) := by
  intro v
  obtain ⟨⟨i,x,h⟩, hv⟩ := (pairCocycle D D rfl).gluingMap_surjective v
  change (pairCocycle D D rfl).chartLift i (x,h) = v at hv
  subst v
  let f : D.cover i → (pairCocycle D D rfl).TotalSpace (F := PairMultiplierGroup D D) :=
    fun x ↦ (pairCocycle D D rfl).chartLift i (x,h)
  have hf : IsLocalHomeomorph f := (chartLift_fixed_isOpenEmbedding D D rfl i h).isLocalHomeomorph
  have he : D.shearDevelopingMap s n hn c hdisj hm ha hc ∘ f =
      (fun x ↦ D.shearDevelopingChart s n hn c hdisj i x h) := by
    funext x
    exact D.shearDevelopingMap_chart s n hn c hdisj hm ha hc i x h
  have hg : IsLocalHomeomorphOn (D.shearDevelopingMap s n hn c hdisj hm ha hc) (f '' Set.univ) := by
    apply IsLocalHomeomorphOn.of_comp_right (s := Set.univ) (f := f)
    · rw [he]
      exact (D.shearDevelopingChart_isLocalHomeomorph s n hn c hdisj k hc hw i h).isLocalHomeomorphOn
    · exact hf.isLocalHomeomorphOn
  exact hg (f x) ⟨x, Set.mem_univ x, rfl⟩

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The descended developing map is proper over a compact Hausdorff base. -/
theorem shearDevelopingMap_isProperMap [CompactSpace X] [T2Space X]
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z) :
    IsProperMap (D.shearDevelopingMap s n hn c hdisj hm ha hc) := by
  let a := Units.mk0 D.multiplier D.multiplier_ne_zero
  let _ := discreteMultiplierShearAction a a m n hm hn ha
  let _ : ProperlyDiscontinuousSMul (PairMultiplierGroup D D) PuncturedComplexPair :=
    discreteMultiplierShear_proper a a m n hm hn ha
  apply ANNS.CousinData.Cocycle.proper_of_compact_base (pairCocycle D D rfl)
    (D.primitivePuncturedChart s n c hdisj)
  · exact D.primitivePuncturedChart_continuous s n c hdisj
  · intro i x g
    rw [D.shearDevelopingMap_chart s n hn c hdisj hm ha hc i x g]
    rfl

/-- Properness and local invertibility make the developed map a covering. -/
theorem shearDevelopingMap_isCoveringMap [CompactSpace X] [T2Space X]
    (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) :
    IsCoveringMap (D.shearDevelopingMap s n hn c hdisj hm ha hc) := by
  let : T2Space ((pairCocycle D D rfl).TotalSpace (F := PairMultiplierGroup D D)) :=
    t2Space_of_coveringMap (pairCocycle_isCoveringMap D D rfl)
  exact isCoveringMap_of_proper_localHomeomorph
    (D.shearDevelopingMap_isProperMap s n hn c hdisj hm ha hc)
    (D.shearDevelopingMap_isLocalHomeomorph s n hn c hdisj hm ha hc k hw)

end ComplexGeometry.LineCocycle.IntegralFlatFrames
