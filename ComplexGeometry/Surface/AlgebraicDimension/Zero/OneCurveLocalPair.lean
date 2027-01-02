module
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCech
import ComplexGeometry.LineBundle.Tensor.Local
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Local coefficients of a Čech primitive in flat frames
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m)

/-- The chosen line-valued primitive restricted to the flat frame cover. -/
def primitiveLocalSection (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (i : X) : (F.power n).sectionsOn (D.cover i) :=
  (F.power n).restrictSections (D.refines i)
    (point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl)

/-- The coefficient of the local primitive in the power of the flat frame. -/
def primitiveCoefficient (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (i : X) (x : D.cover i) : ℂ :=
  (D.primitiveLocalSection n c i).val x / (D.frame i).val x ^ n

/-- The local coefficient is holomorphic on the whole frame domain. -/
theorem primitiveCoefficient_contMDiff (n : ℕ)
    (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0) (i : X) :
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (D.primitiveCoefficient n c i) := by
  let K := F.power n
  let W := D.cover i
  let f : K.sectionsOn W := ⟨(D.frame i).val ^ n, by
    change _ ∈ ((F.power n).pullback (contMDiff_subtypeVal (U := W))).sections
    rw [pullback_power]
    exact ((F.restrict W).powSection (D.frame i) n).property⟩
  have hf : ∀ x, f.val x ≠ 0 := fun x ↦ pow_ne_zero n (D.frame_ne_zero i x)
  exact ((K.restrict W).contMDiff_div f hf (D.primitiveLocalSection n c i))

/-- The second coefficient transforms by the same frame power and the
integer cocycle multiplied by the first coefficient to the given power. -/
theorem primitiveCoefficient_change (s : F.sections) (n : ℕ)
    (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (hc : d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s n) 1 z)
    (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    D.primitiveCoefficient n c j (Opens.inclusion inf_le_right y) =
      frameTransition F D.frame i j y ^ n *
        (D.primitiveCoefficient n c i (Opens.inclusion inf_le_left y) +
          (refinedIntegralTransition U D.cover D.refines z i j y : ℂ) *
            D.coefficient s i (Opens.inclusion inf_le_left y) ^ n) := by
  let x : (U i ⊓ U j : Opens X) := ⟨y.val,D.refines i y.property.1,D.refines j y.property.2⟩
  have h := F.integralPower_primitive_sub s n U z c hc i j x
  have ht : (edge (GX (TopCat.of X) ℤ).obj U z i j inf_le_left inf_le_right).val x =
      refinedIntegralTransition U D.cover D.refines z i j y := by rfl
  rw [ht] at h
  change (D.primitiveLocalSection n c j).val (Opens.inclusion inf_le_right y) -
    (D.primitiveLocalSection n c i).val (Opens.inclusion inf_le_left y) = _ at h
  rw [frameTransition_apply]
  change (D.primitiveLocalSection n c j).val _ / (D.frame j).val _ ^ n =
    ((D.frame i).val _ / (D.frame j).val _) ^ n *
      ((D.primitiveLocalSection n c i).val _ / (D.frame i).val _ ^ n +
        (_ : ℂ) * (s.val y.val / (D.frame i).val _) ^ n)
  have hi := D.frame_ne_zero i (Opens.inclusion inf_le_left y)
  have hj := D.frame_ne_zero j (Opens.inclusion inf_le_right y)
  simp only [div_pow]
  field_simp
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  ring

/-- The local primitive coefficients are nonzero along the normal curve when
they represent the nonvanishing glued normal section. -/
theorem primitiveCoefficient_ne_zero_on_normalization
    {S : Set X} (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (Y : CompactNormalization E S)
    (t : ((F.power n).pullback Y.holomorphic).sections) (ht : ∀ y, t.val y ≠ 0)
    (hmatch : ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
      t.val y = (show (F.power n).sectionsOn (U i) from
        point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨Y.map y,hy⟩)
    (i : X) (y : Y.Source) (hy : Y.map y ∈ D.cover i) :
    D.primitiveCoefficient n c i ⟨Y.map y,hy⟩ ≠ 0 := by
  apply div_ne_zero
  · change (D.primitiveLocalSection n c i).val ⟨Y.map y,hy⟩ ≠ 0
    change (show (F.power n).sectionsOn (U i) from
      point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val
        ⟨Y.map y,D.refines i hy⟩ ≠ 0
    rw [← hmatch i y (D.refines i hy)]
    exact ht y
  · exact pow_ne_zero n (D.frame_ne_zero i ⟨Y.map y,hy⟩)

/-- The two local coefficients cannot vanish at the same point. -/
theorem localPair_ne_zero {S : Set X} (s : F.sections) (hr : F.IsReducedSection s S)
    (n : ℕ) (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (Y : CompactNormalization E S)
    (t : ((F.power n).pullback Y.holomorphic).sections) (ht : ∀ y, t.val y ≠ 0)
    (hmatch : ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
      t.val y = (show (F.power n).sectionsOn (U i) from
        point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨Y.map y,hy⟩)
    (i : X) (x : D.cover i) :
    D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0 := by
  by_cases hf : D.coefficient s i x = 0
  · right
    have hs : s.val x.val = 0 := (D.coefficient_eq_zero_iff s i x).mp hf
    have hx : x.val ∈ S := (hr.eq_zero_iff x.val).mp hs
    have hx' : x.val ∈ range Y.map := by rw [Y.isNormalization.range_eq]; exact hx
    obtain ⟨y,hy⟩ := hx'
    have hy' : Y.map y ∈ D.cover i := by rw [hy]; exact x.property
    have hg := D.primitiveCoefficient_ne_zero_on_normalization n c Y t ht hmatch i y hy'
    simpa [hy] using hg
  · exact Or.inl hf

end ComplexGeometry.LineCocycle.IntegralFlatFrames
