module
public import ComplexGeometry.Divisor.Structure.DivisorKernel
public import ANNS.ChapterII.CechCalculus
public import ComplexGeometry.Divisor.Reduced.ReducedSection
public import ComplexGeometry.Surface.Normalization.CompactNormalization
import ComplexGeometry.Surface.Normalization.SmoothNormalization
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.RingTheory.PicardGroup
public import ComplexGeometry.Surface.AlgebraicDimension.Zero.OneCurveCechGlue

/-!
# Dividing a Čech cochain along a smooth divisor
-/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module CategoryTheory Opposite
open scoped ContDiff Manifold Topology
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

set_option backward.isDefEq.respectTransparency false in
/-- A line-valued zero-cochain vanishing on the normalized divisor is
divisible by its reduced defining section on the same cover. -/
theorem IsReducedSection.exists_cech_division_of_normal_vanishing
    (d : finrank ℂ E = 2) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (n : ℕ) (U : X → Opens X)
    (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
    (hzero : ∀ (i : X) (y : Y.Source) (hy : Y.map y ∈ U i),
      (show (F.power n).sectionsOn (U i) from
        point (additiveSheaf ((F.power n).moduleSheaf)).obj U c i le_rfl).val ⟨Y.map y,hy⟩ = 0) :
    ∃ b : A (additiveSheaf ((F.homLine (F.power n)).moduleSheaf)) U 0,
      cm U (additiveSheafMap (contractSection s (F.power n)).moduleMap) 0 b = c := by
  classical
  let K := F.power n
  let G := additiveSheaf K.moduleSheaf
  let e := LinearEquiv.ofFinrankEq (R := ℂ) E (ℂ × ℂ) (by simp [finrank_prod,d])
  have hd : IsDefiningSection s S := hr.isDefiningSection d hsm
  let t (i : X) : K.sectionsOn (U i) := point G.obj U c i le_rfl
  have hexists (i : X) : ∃ a : (F.homLine K).sectionsOn (U i),
      (contractSection s K).mapOn (U i) a = t i := by
    apply (hd.mem_range_contractSection_iff (t i)).mpr
    intro x hx
    have hx' : x.val ∈ range Y.map := by rw [Y.isNormalization.range_eq]; exact hx
    obtain ⟨y,hy⟩ := hx'
    have hyU : Y.map y ∈ U i := by rw [hy]; exact x.property
    have hh := hzero i y hyU
    simpa [t,hy] using hh
  choose a ha using hexists
  let H := additiveSheaf (F.homLine K).moduleSheaf
  let b : A H U 0 := fun (v : Fin 1 → X) ↦
    (F.homLine K).restrictSections (show (meet (X := TopCat.of X) U v : Opens X) ≤ U (v 0) from
      fun _ hx ↦ hx 0) (a (v 0))
  refine ⟨b,?_⟩
  funext v
  have hv : (meet (X := TopCat.of X) U v : Opens X) ≤ U (v 0) := fun _ hx ↦ hx 0
  change (contractSection s K).mapOn (meet (X := TopCat.of X) U v) ((F.homLine K).restrictSections hv (a (v 0))) = c v
  rw [← (contractSection s K).restrict_mapOn hv, ha]
  have htuple : (fun _ : Fin 1 ↦ v 0) = v := by funext k; fin_cases k; rfl
  change res G.obj hv (point G.obj U c (v 0) le_rfl) = c v
  unfold point part
  rw [res_res]
  change part G.obj U c (fun _ : Fin 1 ↦ v 0) _ = part G.obj U c v le_rfl
  exact part_congr G.obj U c htuple

end ComplexGeometry.LineCocycle
