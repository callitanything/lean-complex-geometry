module

import ComplexGeometry.Surface.Intersection.Local.BranchNormalForm
import ComplexGeometry.Surface.Intersection.Equation.CommonTangent
import ComplexGeometry.Surface.Elliptic.Component.LocalConfiguration
import ComplexGeometry.Surface.Normalization.SmoothNormalization
public import ComplexGeometry.Curve.Branch.OrdinaryDoublePoint
public import ComplexGeometry.Fibration.VerticalDivisor.FiberDivisorSection
public import ComplexGeometry.Surface.Divisor.Degree.CompactDivisor
public import ComplexGeometry.Surface.Elliptic.Basic
public import ComplexGeometry.Surface.MinimalModel.RelativeMinimality
import ComplexGeometry.Surface.Elliptic.Component.PairIntersection
import ComplexGeometry.Surface.Fibration.Intersection.ComponentLocal
import ComplexGeometry.Surface.Fibration.Intersection.FiberIntersection

/-! # A triple point of an elliptic fiber in local coordinates -/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsEllipticFibration

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)

/-- Three components of a relatively minimal elliptic fiber through one
point have local support equal to three distinct lines. -/
theorem triple_components_normal_form (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) (x : X)
    (hxi : x ∈ i.val) (hxj : x ∈ j.val) (hxk : x ∈ k.val) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔
        (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  let sk := (D.component k).reducedSection
  let Li := (D.component i).reducedLine
  let Lj := (D.component j).reducedLine
  let z : X → ℂ := Lj.coeff sj.val (Lj.indexAt x)
  let w : X → ℂ := Li.coeff si.val (Li.indexAt x)
  have hsi : si.val x = 0 := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mpr hxi
  have hsj : sj.val x = 0 := ((D.component j).isReduced_reducedSection.eq_zero_iff x).mpr hxj
  have hsk : sk.val x = 0 := ((D.component k).isReduced_reducedSection.eq_zero_iff x).mpr hxk
  have hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x := Lj.mem_sections_iff_at_index.mp sj.property x
  have hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x := Li.mem_sections_iff_at_index.mp si.property x
  have hz0 : z x = 0 := (Lj.coeff_indexAt _ _).trans hsj
  have hw0 : w x = 0 := (Li.coeff_indexAt _ _).trans hsi
  have htri := f.three_components_form_triangle b hm i j k hij hik hjk hcover
  obtain ⟨a,ha,_,htij⟩ := D.component_intersection_one f.dimension i j hij htri.2.1
  have hxa : x = a := by
    have hh : x ∈ i.val ∩ j.val := ⟨hxi,hxj⟩
    rw [ha] at hh
    simpa using hh
  subst a
  obtain ⟨a,ha,hik1,_⟩ := D.component_intersection_one f.dimension i k hik htri.2.2.1
  have hxa : x = a := by
    have hh : x ∈ i.val ∩ k.val := ⟨hxi,hxk⟩
    rw [ha] at hh
    simpa using hh
  subst a
  obtain ⟨a,ha,_,htjk⟩ := D.component_intersection_one f.dimension j k hjk htri.2.2.2
  have hxa : x = a := by
    have hh : x ∈ j.val ∩ k.val := ⟨hxj,hxk⟩
    rw [ha] at hh
    simpa using hh
  subst a
  have hi : Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)) := by
    intro v v' hv
    apply htij
    exact Prod.ext (congrArg Prod.snd hv) (congrArg Prod.fst hv)
  have haxis : ∀ᶠ y in 𝓝 x, w y = 0 ↔ si.val y = 0 := by
    filter_upwards [(Li.domain (Li.indexAt x)).isOpen.mem_nhds (Li.mem_domain x)] with y hy
    exact Li.coeff_eq_zero_iff si.val hy
  have hs : IsDefiningSection si i.val :=
    (D.component i).isReduced_reducedSection.isDefiningSection f.dimension
      (f.component_smooth_of_reducible b hm i j hij)
  have hf : (commonZeros si sk).Finite := by
    rw [(D.component i).commonZeros_reducedSection (D.component k)]
    exact D.finite_inter_components i f.dimension k hik
  have htrans : Injective ((modelDifferential E ℂ z x).prod (sectionDifferential sk x)) := htjk
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,f.dimension])
  obtain ⟨q,hq,hq0,hqi,hqj,hqk⟩ := exists_section_branch_coordinates e hz hz0 hw hw0 hi
    haxis hs hsk (isolatedCommonZeroAt_of_finite x hf) htrans
  have hcover' (y : X) : y ∈ p ⁻¹' {b} ↔ y ∈ i.val ∨ y ∈ j.val ∨ y ∈ k.val := by
    rw [← fiberDivisor_support f.holomorphic b, ← D.hypersurface.iUnion_components]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a',ha'⟩
      rcases hcover a' with rfl | rfl | rfl
      · exact .inl ha'
      · exact .inr (.inl ha')
      · exact .inr (.inr ha')
    · rintro (ha | ha | ha)
      · exact ⟨i,ha⟩
      · exact ⟨j,ha⟩
      · exact ⟨k,ha⟩
  refine ⟨q,hq,hq0,?_⟩
  filter_upwards [hqi,hqj,hqk,(Lj.domain (Lj.indexAt x)).isOpen.mem_nhds (Lj.mem_domain x)] with y hqi' hqj' hqk' hy
  rw [hcover' y]
  have hjzero : (y ∈ j.val) ↔ z y = 0 :=
    ((D.component j).isReduced_reducedSection.eq_zero_iff y).symm.trans
      (Lj.coeff_eq_zero_iff sj.val hy).symm
  have hizero : (y ∈ i.val) ↔ si.val y = 0 :=
    ((D.component i).isReduced_reducedSection.eq_zero_iff y).symm
  have hkzero : (y ∈ k.val) ↔ sk.val y = 0 :=
    ((D.component k).isReduced_reducedSection.eq_zero_iff y).symm
  rw [hizero,hjzero,hkzero,hqi',hqj',hqk',hik1,pow_one]
  tauto

/-- When two components of a relatively minimal elliptic fiber meet in one
point, the reduced support has a quadratic tangency at that point. -/
theorem two_components_tangent_normal_form (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) (x : X) (hpoint : i.val ∩ j.val = {x}) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔
        (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2 := by
  classical
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  let si := (D.component i).reducedSection
  let sj := (D.component j).reducedSection
  let Li := (D.component i).reducedLine
  let w : X → ℂ := Li.coeff si.val (Li.indexAt x)
  have hx : x ∈ i.val ∩ j.val := by rw [hpoint]; simp
  have hsi : si.val x = 0 := ((D.component i).isReduced_reducedSection.eq_zero_iff x).mpr hx.1
  have hsj : sj.val x = 0 := ((D.component j).isReduced_reducedSection.eq_zero_iff x).mpr hx.2
  have hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x := Li.mem_sections_iff_at_index.mp si.property x
  have hw0 : w x = 0 := (Li.coeff_indexAt _ _).trans hsi
  have htwo := f.two_components_intersection_eq_two b hm i j hij hcover
  have hcases := D.component_intersection_two f.dimension i j hij htwo
  have hlen : localIntersection si sj x = 2 ∧
      ¬ Injective ((sectionDifferential si x).prod (sectionDifferential sj x)) := by
    rcases hcases with ⟨a,ha,hlen,hn⟩ | ⟨a,c,hac,ha,_,_,_,_⟩
    · have hax : a = x := by
        have hmem : a ∈ i.val ∩ j.val := by rw [ha]; simp
        rw [hpoint] at hmem
        simpa using hmem
      subst a
      exact ⟨hlen,hn⟩
    · have hax : a = x := by
        have hmem : a ∈ i.val ∩ j.val := by rw [ha]; simp
        rw [hpoint] at hmem
        simpa using hmem
      have hcx : c = x := by
        have hmem : c ∈ i.val ∩ j.val := by rw [ha]; simp
        rw [hpoint] at hmem
        simpa using hmem
      exact (hac (hax.trans hcx.symm)).elim
  have hs : IsDefiningSection si i.val :=
    (D.component i).isReduced_reducedSection.isDefiningSection f.dimension
      (f.component_smooth_of_reducible b hm i j hij)
  have ht : IsDefiningSection sj j.val :=
    (D.component j).isReduced_reducedSection.isDefiningSection f.dimension
      (f.component_smooth_of_reducible b hm j i hij.symm)
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,f.dimension])
  obtain ⟨z,hz,hz0,hi,htrans⟩ := exists_coordinate_for_common_tangent (X := X) (x := x) e
    (sectionDifferential si x) (sectionDifferential sj x) (hs.transverse x hsi)
      (ht.transverse x hsj) hlen.2
  have haxis : ∀ᶠ y in 𝓝 x, w y = 0 ↔ si.val y = 0 := by
    filter_upwards [(Li.domain (Li.indexAt x)).isOpen.mem_nhds (Li.mem_domain x)] with y hy
    exact Li.coeff_eq_zero_iff si.val hy
  have hf : (commonZeros si sj).Finite := by
    rw [(D.component i).commonZeros_reducedSection (D.component j)]
    exact D.finite_inter_components i f.dimension j hij
  obtain ⟨q,hq,hq0,hqi,_,hqj⟩ := exists_section_branch_coordinates e hz hz0 hw hw0 hi
    haxis hs hsj (isolatedCommonZeroAt_of_finite x hf) htrans
  have hcover' (y : X) : y ∈ p ⁻¹' {b} ↔ y ∈ i.val ∨ y ∈ j.val := by
    rw [← fiberDivisor_support f.holomorphic b, ← D.hypersurface.iUnion_components]
    simp only [mem_iUnion]
    constructor
    · rintro ⟨a',ha'⟩
      rcases hcover a' with rfl | rfl
      · exact .inl ha'
      · exact .inr ha'
    · rintro (ha | ha)
      · exact ⟨i,ha⟩
      · exact ⟨j,ha⟩
  refine ⟨q,hq,hq0,?_⟩
  filter_upwards [hqi,hqj] with y hqi' hqj'
  rw [hcover' y]
  have hizero : (y ∈ i.val) ↔ si.val y = 0 :=
    ((D.component i).isReduced_reducedSection.eq_zero_iff y).symm
  have hjzero : (y ∈ j.val) ↔ sj.val y = 0 :=
    ((D.component j).isReduced_reducedSection.eq_zero_iff y).symm
  rw [hizero,hjzero,hqi',hqj',hlen.1]

/-- A two-component fiber has either a quadratic tangency or two nodes. -/
theorem two_components_normal_form_or_nodes (hm : IsRelativelyMinimal E p)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    (∃ (x : X) (q : X → ℂ × ℂ), i.val ∩ j.val = {x} ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔ (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2) ∨
    (∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y) := by
  have h := f.two_components_local_alternatives b hm i j hij hcover
  rcases h with ⟨x,hset,_,_⟩ | ⟨x,y,hxy,hset,hx,hy⟩
  · obtain ⟨q,hq,hq0,hform⟩ := f.two_components_tangent_normal_form b hm i j hij hcover x hset
    exact .inl ⟨x,q,hset,hq,hq0,hform⟩
  · exact .inr ⟨x,y,hxy,hset,hx,hy⟩

/-- A three-component fiber has either three distinct nodes or one point
where its support has the local form of three distinct lines. -/
theorem three_components_normal_form_or_nodes (hm : IsRelativelyMinimal E p)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    (∃ (x : X) (q : X → ℂ × ℂ), i.val ∩ j.val = {x} ∧ i.val ∩ k.val = {x} ∧ j.val ∩ k.val = {x} ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔
        (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1) ∨
    (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ i.val ∩ j.val = {x} ∧
      i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z) := by
  have h := f.three_components_local_alternatives b hm i j k hij hik hjk hcover
  obtain ⟨x,y,z,hx,hy,hz,hcase⟩ := h
  rcases hcase with ⟨hxy,hyz,_,_,_⟩ | ⟨hxy,hxz,hyz,hnx,hny,hnz⟩
  · have hxm : x ∈ i.val ∩ j.val := by rw [hx]; simp
    have hym : y ∈ i.val ∩ k.val := by rw [hy]; simp
    have hxk : x ∈ k.val := by simpa [hxy] using hym.2
    obtain ⟨q,hq,hq0,hform⟩ :=
      f.triple_components_normal_form b hm i j k hij hik hjk hcover x hxm.1 hxm.2 hxk
    refine .inl ⟨x,q,hx,?_,?_,hq,hq0,hform⟩
    · simpa [hxy] using hy
    · simpa [hxy,hyz] using hz
  · exact .inr ⟨x,y,z,hxy,hxz,hyz,hx,hy,hz,hnx,hny,hnz⟩

end ComplexGeometry.IsEllipticFibration
