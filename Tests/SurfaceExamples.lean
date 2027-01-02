import ComplexGeometry

/-! Examples of surface geometry, local calculations and classification. -/

open ComplexGeometry Module Set TauCeti
open scoped ContDiff Manifold

noncomputable section

namespace ComplexGeometry.Tests

section FiberResidueTests

open Function TopologicalSpace LineCocycle LineCocycle.IsDefiningSection
open scoped Topology
open CategoryTheory Limits Opposite TauCeti.RiemannSurface

variable {E : Type} {ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (η : (canonicalLine E M).sections)

variable [T2Space M]
  (hc : ∀ b, Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  (hv : ∀ b, Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) 1))

omit [T2Space D] in
include hpr hc hv in
example (b : B) (u : moduleStalk (holomorphicFirstDirectImage hp) b) :
    ∃ (U : Opens B) (hb : b ∈ U)
      (v : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U)),
      moduleStalkMap b (principalPartsBoundary hj hs he hd hp) (moduleGerm _ hb v) = u :=
  exists_principalParts_of_fiber_vanishing hj hs he hd hp hpr b (hc b) (hv b) u

include hc hv in
example {κ : Type*} {R : LineCocycle ℂ B κ} (φ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (ht : ∀ b, ∃ x, (p ∘ j) x = b ∧
      ((canonicalLine E M).pullback hj).vanishingOrder ((canonicalLine E M).pullbackSections hj η) x <
        localMultiplicity (p ∘ j) x) :
    ∃! ψ : holomorphicFirstDirectImage hp ≅ (canonicalLine ℂ B).moduleSheaf,
      principalPartsBoundary hj hs he hd hp ≫ ψ.hom =
        principalPartsTrace hj hs e he hd hp hpr hf η :=
  existsUnique_firstImageResidue_of_fibers hj hs e he hd hp hpr hf η hc hv φ ht

end FiberResidueTests

section BranchJetTests

open Function Module holomorphicGerms LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

example (b : B) (t : holomorphicGerms ℂ b →ₗ[ℂ] ℂ) :
    ∃ u, t u = 0 ∧ u ∣ parameter b := by
  simpa using exists_dvd_parameter_pow_of_finrank_le t 1 (by simp)

variable [T2Space B] [CompactSpace B] [ConnectedSpace B] {ι : Type*} (L : LineCocycle ℂ B ι)

example (D : Function.locallyFinsupp B ℤ) (hD : 0 ≤ D)
    (hd : 2 * (curveGenus B : ℤ) - 2 + CurveDivisor.degree D < L.degree)
    (u : ∀ b : B, holomorphicGerms ℂ b) :
    ∃ t : L.sections, ∀ b, parameter b ^ (D b).toNat ∣ sectionGerm t b - u b :=
  L.exists_section_mod_parameter_pow D hD hd u

example {t : L.sections} (ht : t ≠ 0) {n : ℕ} {x : Fin n → B} (hi : Injective x)
    (hz : ∀ j, t.val (x j) = 0) : (n : ℤ) ≤ L.degree :=
  card_le_degree_of_distinct_zeros ht hi hz

end BranchJetTests

section NormalizationVanishingTests

open Module LineCocycle holomorphicGerms

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set X} {i : B → X}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B]
  (h : IsCurveNormalization E S i) (d : finrank ℂ E = 2)
  (ha : IsAnalyticHypersurface E S)

include d ha in
example (x : X) (v : ∀ a : ↥(i ⁻¹' {x}), holomorphicGerms ℂ a.val)
    (hv : ∀ a, parameter a.val ^ (h.delta x + h.delta x * h.delta x) ∣ v a) :
    v ∈ Set.range (fiberPullback h.holomorphic x) := by
  apply h.mem_range_fiberPullback_of_jet d ha x v
  intro a
  rw [h.branchJetDivisor_toNat,show i a.val = x from a.property]
  exact hv a

variable [ConnectedSpace B] {ι κ : Type*} {L : LineCocycle E X ι}
  {s : L.sections} (K : LineCocycle E X κ)

example (hr : L.IsReducedSection s S)
    (hd : 2 * (curveGenus B : ℤ) - 2 +
      CurveDivisor.degree (h.branchJetDivisor d hr.isAnalyticHypersurface) <
      (K.pullback h.holomorphic).degree) :
    Subsingleton (moduleCohomology (divisorModule s K) 1) :=
  h.subsingleton_cohomology_one_of_degree d K hr hd

variable (D : IsCompactDivisor s)

example : ∃ n : ℤ, ∀ {ν : Type} (A : LineCocycle E X ν),
    (∀ j, n < A.degreeOnCurve (D.normalization j d).holomorphic) →
    Subsingleton (moduleCohomology (divisorModule s A) 1) :=
  D.exists_bound_cohomology_one d

include D d in
example : ∃ n : ℕ, 0 < n ∧ ∀ {ν : Type} {A : LineCocycle E X ν} (t : A.sections),
    (commonZeros s t).Finite →
    (∀ j : ↥(divisorComponents s), ∃ x : Fin n → X, Function.Injective x ∧
      ∀ r, x r ∈ j.val ∧ t.val (x r) = 0) →
    Subsingleton (moduleCohomology (divisorModule s A) 1) :=
  D.exists_point_bound_cohomology_one d

end NormalizationVanishingTests

section HorizontalPointTests

open Function
open scoped Topology
open CategoryTheory Limits LineCocycle LineCocycle.IsDefiningSection

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (hpr : IsProperMap p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hpr hc in
example : ∃ n : ℕ, 0 < n ∧ ∀ {ι : Type} {L : LineCocycle E X ι} {s : L.sections}
      {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
      {j : D → X} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
      (he : Topology.IsClosedEmbedding j)
      (hd : ∀ y, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y)),
      ((p ∘ j) ⁻¹' {b}).Finite →
      (∀ C : ↥(divisorComponents (fiberDivisorSection hp b)),
        ∃ x : Fin n → X, Injective x ∧ ∀ r, x r ∈ C.val ∧ x r ∈ range j) →
      ∀ᶠ z in 𝓝 b, Surjective (moduleStalkMap z (principalPartsBoundary hj hs he hd hp)) :=
  exists_point_bound_principalPartsBoundary hp b hpr hc e

end HorizontalPointTests

section HorizontalBoxTests

open Function Filter TopologicalSpace
open scoped Topology Function

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}
  (H : HorizontalBox E p b x) {w : ℂ} (hw : w ∈ H.parameters)

example {W : Set X} (h : IsHolomorphicSliceAt ℂ ℂ E (p ⁻¹' {b}) x)
    (hp : ContinuousAt p x) (hx : p x = b) (hW : W ∈ 𝓝 x) :
    ∃ A : HorizontalBox E p b x, A.patch ⊆ W :=
  h.exists_horizontalBox hp hx hW

example : H.disc (H.chart x).1 ∩ p ⁻¹' {b} = {x} := by
  rw [H.inter_fiber_disc H.center_mem,H.point_center]

variable [T2Space X] [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (U : Opens B)

include hw hp in
example (y : B) : (H.disc w ∩ p ⁻¹' {y}).Finite :=
  H.finite_inter_fiber_disc hp hw y

include hw e in
example : IsSmoothHypersurface ℂ E (H.discOn hp.continuous (H.baseOpen hp.continuous) w) :=
  H.smooth_discOn hp.continuous _ hw le_rfl e

example {D : Set X} (h : IsSmoothHorizontalCurve E p D) (y : U) :
    (((tubeProjection hp.continuous U) ∘
      (Subtype.val : ↥((Subtype.val : fiberTube hp.continuous U → X) ⁻¹' D) → _)) ⁻¹' {y}).Finite :=
  (h.onTube hp.continuous U).finite_preimage y

variable {ι : Type} [Finite ι] {a : ι → X} (A : ∀ i, HorizontalBox E p b (a i))

example : ∃ V : Opens B, b ∈ V ∧ ∀ i, V ≤ (A i).baseOpen hp.continuous :=
  HorizontalBox.exists_baseOpen A hp.continuous

include e in
example (hd : Pairwise (Disjoint on fun i ↦ (A i).patch)) (hb : b ∈ U)
    (hU : ∀ i, U ≤ (A i).baseOpen hp.continuous) (n : ℕ) :
    ∃ D : Set (fiberTube hp.continuous U), IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D ∧
      ∀ i, (A i).discOn hp.continuous U ((A i).chart (a i)).1 ⊆ D ∧
        ∃ f : Fin n → fiberTube hp.continuous U, Injective f ∧
          ∀ r, p (f r).val = b ∧ (f r).val ∈ (A i).patch ∧ f r ∈ D := by
  obtain ⟨D,hD,_,h⟩ := HorizontalBox.exists_curve_of_disjoint A hd hp e U hb hU n
  exact ⟨D,hD,h⟩

end HorizontalBoxTests

section MarkedHorizontalTests

open Filter Function LineCocycle TopologicalSpace
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hr : x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}))
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite) (hx : x ∉ Z)

example {S : Set X} (ha : IsAnalyticHypersurface E S) (hk : IsCompact S)
    {U : Opens X} (hu : S ⊆ U) :
    analyticComponents E ((Subtype.val : U → X) ⁻¹' S) =
      range (fun C : ↥(analyticComponents E S) ↦ (Subtype.val : U → X) ⁻¹' C.val) :=
  ha.analyticComponents_onOpen hk hu

example {S C : Set X} (ha : IsAnalyticHypersurface E S) (hi : C ∈ analyticComponents E S)
    (d : finrank ℂ E = 2) : (C ∩ hypersurfaceRegularLocus E S).Infinite :=
  ha.infinite_regular_component hi d

include hc in
example {U : Opens B} (hb : b ∈ U) :
    Dense {y | (fiberDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩).val y ≠ 0} :=
  dense_fiberDivisor_onTube hp hc hb

include hc hpr in
example (d : finrank ℂ E = 2) :
    ∃ n : ℕ, 0 < n ∧ ∀ {D : Set X}, IsSmoothHorizontalCurve E p D →
      (∀ C : ↥(analyticComponents E (p ⁻¹' {b})), ∃ f : Fin n → X,
        Injective f ∧ ∀ r, f r ∈ C.val ∧ f r ∈ D) →
      ∀ {ι : Type} {L : LineCocycle E X ι} {s : L.sections}, IsDefiningSection s D →
        Subsingleton (moduleCohomology (divisorModule (fiberDivisorSection hp b) L) 1) :=
  exists_point_bound_horizontal hp hc hpr d

include hc hpr in
example {D : Set X} (hD : IsSmoothHorizontalCurve E p D)
    (hv : Subsingleton (moduleCohomology
      (divisorModule (fiberDivisorSection hp b) (hD.smooth.line)) 1)) :
    Surjective (moduleStalkMap b (hD.boundary hp)) :=
  (hD.eventually_surjective_boundary hp hpr hc hv).self_of_nhds

include hc hpr hr hz hf hx in
example :
    ∃ (H : HorizontalBox E p b x) (V : Opens B), b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ H.discOn hp.continuous U (H.chart x).1 ⊆ D ∧
          Subsingleton (moduleCohomology (divisorModule
            (fiberDivisorSection (contMDiff_tubeProjection hp U) ⟨b,hb⟩) (hD.smooth.line)) 1) ∧
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U))) :=
  exists_marked_principalParts hp hc hpr e hr hz hf hx

include hc hpr hr in
example :
    ∃ (U : Opens B) (hb : b ∈ U) (D : Set (fiberTube hp.continuous U))
        (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
      x ∈ Subtype.val '' D ∧
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.boundary (contMDiff_tubeProjection hp U))) := by
  obtain ⟨H,V,hV,ht⟩ := exists_marked_principalParts hp hc hpr e hr
    isClosed_empty (by simp) (notMem_empty _)
  obtain ⟨D,hD,_,hs,_,h⟩ := ht V hV le_rfl
  have he : p x = b := hr.1
  have hy : x ∈ fiberTube hp.continuous V := show p x ∈ V by rw [he]; exact hV
  refine ⟨V,hV,D,hD,⟨⟨x,hy⟩,hs ?_,rfl⟩,h.self_of_nhds⟩
  change x ∈ H.disc (H.chart x).1
  simpa only [H.point_center] using H.point_mem_disc (H.chart x).1

end MarkedHorizontalTests

section TransverseDivisionTests

open Function LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  {ι : Type*} {κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

variable (D : IsCompactDivisor s) (d : Module.finrank ℂ E = 2)
  {Z : Set X} (hf : (Z ∩ {x | s.val x = 0}).Finite)

include D d hf in
example (hn : ¬ DividesSection s t) :
    ∃ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}, x ∉ Z ∧
      ∀ c : ℂ → X, c 0 = x → IsTransverseArc E {y | s.val y = 0} c →
        K.orderAlong t c < L.orderAlong s c :=
  D.exists_transverse_order_lt d hf hn

include D d in
example :
    DividesSection s t ↔
      ∀ x ∈ hypersurfaceRegularLocus E {y | s.val y = 0},
        ∃ c : ℂ → X, c 0 = x ∧ IsTransverseArc E {y | s.val y = 0} c ∧
          L.orderAlong s c ≤ K.orderAlong t c := by
  simpa using D.dividesSection_iff_transverse (t := t) d (Z := ∅) (by simp)

end TransverseDivisionTests

section HorizontalTraceTests

open Function Filter TopologicalSpace LineCocycle Opposite
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  (η : (canonicalLine E X).sections)

example (H : HorizontalBox E p b x) : IsTransverseArc E (p ⁻¹' {b}) H.axis ∧ H.axis 0 = x :=
  ⟨H.axis_transverse,H.axis_zero⟩

example (T : Opens X) :
    (jacobianIso (isLocalDiffeomorph_subtypeVal (𝕜 := ℂ) (E := E) T)).sectionsEquiv
      ((canonicalLine E X).toOpen T η) =
    canonicalOpenEquiv E T ((canonicalLine E X).toOpen T η) :=
  jacobianIso_subtypeVal_sectionsEquiv T _

variable {D : Set X} (hD : IsSmoothHorizontalCurve E p D)

example {u v : moduleStalk (hD.parts hp) b}
    (h : moduleStalkMap b (hD.boundary hp) u = moduleStalkMap b (hD.boundary hp) v) :
    moduleStalkMap b (hD.trace hp e hpr η) u = moduleStalkMap b (hD.trace hp e hpr η) v :=
  hD.trace_congr hp e hpr η b h

example :
    (∃ (U : Opens B) (hb : b ∈ U) (v : (hD.parts hp).val.obj (op U)),
        (show (canonicalLine ℂ B).sectionsOn U from
          (hD.trace hp e hpr η).val.app (op U) v).val ⟨b,hb⟩ ≠ 0) ↔
      letI := hD.smooth.embeddedAtlas.chartedSpace
      let j := hD.smooth.embeddedAtlas.contMDiff_val
      ∃ y : D, p y.val = b ∧
        ((canonicalLine E X).pullback j).vanishingOrder ((canonicalLine E X).pullbackSections j η) y <
          TauCeti.RiemannSurface.localMultiplicity (p ∘ (Subtype.val : D → X)) y :=
  hD.exists_trace_ne_zero_iff hp e hpr η b

include hc hz hf in
example (hn : ¬ DividesSection (fiberDivisorSection hp b) η) :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          (∀ᶠ y in 𝓝 (⟨b,hb⟩ : U),
            Surjective (moduleStalkMap y (hD.boundary (contMDiff_tubeProjection hp U)))) ∧
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T ((canonicalLine E X).toOpen T η)
          ∃ (W : Opens U) (hw : (⟨b,hb⟩ : U) ∈ W) (v : (hD.parts f).val.obj (op W)),
            (show (canonicalLine ℂ U).sectionsOn W from
              (hD.trace f e g ηU).val.app (op W) v).val ⟨⟨b,hb⟩,hw⟩ ≠ 0 :=
  exists_generating_horizontal_trace hp hc hpr e hz hf η hn

end HorizontalTraceTests

section EvaluationTraceTests

open Function Filter TopologicalSpace LineCocycle CategoryTheory Opposite holomorphicGerms
open scoped Topology

variable {X E B : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} {b : B} {x : X}

variable [T2Space B] [IsManifold 𝓘(ℂ) ∞ B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hc : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hpr : IsProperMap p)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

example : ¬ DividesSection (fiberDivisorSection hp b) (evaluationHom hp φ.hom) :=
  not_divides_evaluationHom hp φ b

variable {U : Opens B} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

example : (evaluationFrameIso hp hs (canonicalLine E X)).sectionsEquiv
    (((A.pullback hp).homLine (canonicalLine E X)).toOpen
      (fiberTube hp.continuous U) (evaluationHom hp φ.hom)) = directApp hp φ.hom U s :=
  evaluationFrameIso_sectionsEquiv hp φ.hom hs

example : (canonicalFrameEvaluation hp hs).sectionsEquiv
    (((A.pullback hp).homLine (canonicalLine E X)).toOpen
      (fiberTube hp.continuous U) (evaluationHom hp φ.hom)) =
    canonicalOpenEquiv E (fiberTube hp.continuous U) (directApp hp φ.hom U s) :=
  canonicalFrameEvaluation_apply hp φ.hom hs

variable {P : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  (f : P ⟶ A.moduleSheaf)

example : Surjective (moduleStalkMap b f) ↔
    ∃ v : moduleStalk P b, IsUnit (A.stalkEquiv b (moduleStalkMap b f v)) :=
  surjective_stalkMap_iff_exists_unit f b

example (h : Surjective (moduleStalkMap b f)) :
    ∀ᶠ c in 𝓝 b, Surjective (moduleStalkMap c f) :=
  (isOpen_surjective_stalkMap f).eventually_mem h

include hc hz hf in
example :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∀ᶠ y in 𝓝 (⟨b,hb⟩ : U), Surjective (moduleStalkMap y (hD.boundary f)) ∧
            Surjective (moduleStalkMap y (hD.trace f e g ηU)) :=
  exists_evaluation_trace_surjections hp hc hpr e hz hf φ

include hc in
example :
    ∃ (V : Opens B) (hb : b ∈ V) (D : Set (fiberTube hp.continuous V))
      (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous V) D)
      (r : A.sectionsOn V), (∀ y, r.val y ≠ 0) ∧
      let q := contMDiff_tubeProjection hp V
      let g := isProperMap_tubeProjection hp.continuous hpr V
      let η := canonicalOpenEquiv E (fiberTube hp.continuous V) (directApp hp φ.hom V r)
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.boundary q)) ∧
      Surjective (moduleStalkMap ⟨b,hb⟩ (hD.trace q e g η)) := by
  obtain ⟨_,_,_,V,hb,hV,ht⟩ :=
    exists_evaluation_trace_surjections hp hc hpr e isClosed_empty (by simp) φ
  obtain ⟨D,hD,_,_,hm⟩ := ht V hb le_rfl
  exact ⟨V,hb,D,hD,A.localFrame hV,A.localFrame_ne_zero hV,
    (hm _ (A.localFrame_ne_zero hV)).self_of_nhds⟩

end EvaluationTraceTests

section CommonFrameTests

open CategoryTheory TopologicalSpace Function OpenImage Oka.Transfer Oka.Grauert.Locality

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Opens B} {b : B} {P M N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {ι : Type*} {L : LineCocycle ℂ B ι} (f : P ⟶ M) (g : P ⟶ L.moduleSheaf)
  (hb : b ∈ U) {s : HolomorphicModule.onOpen M U} (hs : HolomorphicModule.IsFrame M s)
  (hf : Surjective (moduleStalkMap b f)) (hg : Surjective (moduleStalkMap b g))
  (h : ∀ y ∈ U, ∀ v w, moduleStalkMap y f v = moduleStalkMap y f w →
    moduleStalkMap y g v = moduleStalkMap y g w)

include hs in
example (e : M ≅ N) : HolomorphicModule.IsFrame N (U := U) (action e.hom U s) :=
  isFrame_map_iso e hs

include hb hs hf hg h in
example : ∃ V : Opens B, b ∈ V ∧ V ≤ U ∧ ∃ a : Sec P V,
    HolomorphicModule.IsFrame M (U := V) (action f V a) ∧
    HolomorphicModule.IsFrame L.moduleSheaf (U := V) (action g V a) :=
  exists_simultaneous_frame f g hb hs hf hg (h b hb)

include hb hs hf hg h in
example : ∃ V : Opens B, b ∈ V ∧ V ≤ U ∧ Epi ((resF V _).map f) ∧
    ∃! φ : Oka.Stein.Open.restrict V M ≅ Oka.Stein.Open.restrict V L.moduleSheaf,
      (resF V _).map f ≫ φ.hom = (resF V _).map g :=
  existsUnique_local_factor f g hb hs hf hg h

end CommonFrameTests

section EllipticLocalResidueTests

open Function TopologicalSpace
open CategoryTheory Oka.Grauert.Locality

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [PreconnectedSpace X] (hpr : IsProperMap p)
  [PreconnectedSpace B] (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c}))
  (hg : (regularFiberAtlas e hp c hd).genus = 1)

open LineCocycle HolomorphicModule

include hpr hc hg

variable [Nontrivial B] (b : B) {Z : Set X} (hz : IsClosed Z) (hf : (Z ∩ p ⁻¹' {b}).Finite)
  {ι : Type*} {A : LineCocycle ℂ B ι}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)

example (U : Opens B) (hU : IsConnected (U : Set B)) :
    Nonempty (FrameCover (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) U) :=
  nonempty_firstImage_frameCover_tube hp hpr e c hd hc hg U hU

include hz hf in
example :
    ∃ x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}), x ∉ Z ∧
      ∃ V : Opens B, b ∈ V ∧ IsConnected (V : Set B) ∧ V ≤ A.domain (A.indexAt b) ∧
      ∀ (U : Opens B) (hb : b ∈ U), IsConnected (U : Set B) → U ≤ V →
        ∃ (D : Set (fiberTube hp.continuous U))
          (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous U) D),
          D ⊆ Subtype.val ⁻¹' Zᶜ ∧ x ∈ Subtype.val '' D ∧
          ∀ s : A.sectionsOn U, (∀ y, s.val y ≠ 0) →
          let f := contMDiff_tubeProjection hp U
          let g := isProperMap_tubeProjection hp.continuous hpr U
          let T := fiberTube hp.continuous U
          let ηU := canonicalOpenEquiv E T (directApp hp φ.hom U s)
          ∃ W : Opens U, (⟨b,hb⟩ : U) ∈ W ∧ Epi ((resF W _).map (hD.boundary f)) ∧
            ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage f) ≅
                Oka.Stein.Open.restrict W (canonicalLine ℂ U).moduleSheaf,
              (resF W _).map (hD.boundary f) ≫ ψ.hom = (resF W _).map (hD.trace f e g ηU) :=
  exists_elliptic_local_residue hp hpr e c hd hc hg b hz hf φ

example :
    ∃ (V : Opens B) (hb : b ∈ V) (D : Set (fiberTube hp.continuous V))
      (hD : IsSmoothHorizontalCurve E (tubeProjection hp.continuous V) D)
      (r : A.sectionsOn V), (∀ y, r.val y ≠ 0) ∧
      let q := contMDiff_tubeProjection hp V
      let g := isProperMap_tubeProjection hp.continuous hpr V
      let η := canonicalOpenEquiv E (fiberTube hp.continuous V) (directApp hp φ.hom V r)
      ∃ W : Opens V, (⟨b,hb⟩ : V) ∈ W ∧
        ∃! ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage q) ≅
            Oka.Stein.Open.restrict W (canonicalLine ℂ V).moduleSheaf,
          (resF W _).map (hD.boundary q) ≫ ψ.hom = (resF W _).map (hD.trace q e g η) := by
  obtain ⟨_,_,_,V,hb,hconn,hV,ht⟩ :=
    exists_elliptic_local_residue hp hpr e c hd hc hg b isClosed_empty (by simp) φ
  obtain ⟨D,hD,_,_,hm⟩ := ht V hb hconn le_rfl
  obtain ⟨W,hW,_,h⟩ := hm _ (A.localFrame_ne_zero hV)
  exact ⟨V,hb,D,hD,A.localFrame hV,A.localFrame_ne_zero hV,W,hW,h⟩

end EllipticLocalResidueTests

section BoundaryNaturalityTests

open CategoryTheory CategoryTheory.Limits RightBoundary

variable {C D A B : Type*} [Category* C] [Abelian C] [EnoughInjectives C]
  [Category* D] [Abelian D] [Category* A] [Abelian A] [EnoughInjectives A]
  [Category* B] [Abelian B] {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
  {G : A ⥤ B} [G.Additive] [PreservesFiniteLimits G]
  {H : C ⥤ A} [H.Additive] [H.PreservesHomology]
  {K : D ⥤ B} [K.Additive] [K.PreservesHomology]
  (e : F ⋙ K ≅ H ⋙ G) (hi : ∀ X : C, CategoryTheory.Injective (H.obj (Injective.under X)))
  {S T : ShortComplex C} (h : S.ShortExact) (k : T.ShortExact) (φ : S ⟶ T)

example (q : ℕ) :
    rightDerivedδ h F q ≫ (F.rightDerived (q+1)).map φ.τ₁ =
      (F.rightDerived q).map φ.τ₃ ≫ rightDerivedδ k F q :=
  rightDerivedδ_naturality h k φ F q

example :
    rightDerivedBoundary h F ≫ (F.rightDerived 1).map φ.τ₁ =
      F.map φ.τ₃ ≫ rightDerivedBoundary k F :=
  rightDerivedBoundary_naturality h k φ F

example {X Y : C} (a : X ⟶ Y) :
    K.map ((F.rightDerived 1).map a) ≫ (firstIso e hi Y).hom =
      (firstIso e hi X).hom ≫ (G.rightDerived 1).map (H.map a) :=
  firstIso_naturality e hi a

example :
    K.map (rightDerivedBoundary h F) ≫ (firstIso e hi S.X₁).hom =
      e.hom.app S.X₃ ≫ rightDerivedBoundary (map_shortExact h H) G :=
  boundary_firstIso e hi h

example [CategoryTheory.Injective S.X₂] [CategoryTheory.Injective (H.obj S.X₂)] :
    sequenceIso e h = firstIso e hi S.X₁ :=
  unique_firstIso e hi h

example (X : C) (f : K.obj ((F.rightDerived 1).obj X) ⟶ (G.rightDerived 1).obj (H.obj X)) :
    f = (firstNatIso e hi).hom.app X ↔
      K.map (rightDerivedBoundary (shortExact_injectiveSequence X) F) ≫ f =
        e.hom.app (injectiveSequence X).X₃ ≫
          rightDerivedBoundary (map_shortExact (shortExact_injectiveSequence X) H) G :=
  eq_firstIso_hom_iff e hi X f

end BoundaryNaturalityTests

section PrincipalPartsNaturalityTests

open LineCocycle LineCocycle.IsDefiningSection CategoryTheory CategoryTheory.Limits
  Opposite TopologicalSpace

variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : L.sections}
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  {j : D → M} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {T : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E M))}
  (hT : T.ShortExact) (φ : hs.principalPartsSequence hj ⟶ T)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward

example :
    principalPartsBoundary hj hs he hd hp ≫ higherDirectImageMap hp 1 φ.τ₁ =
      (holomorphicPushforward hp).map φ.τ₃ ≫ rightDerivedBoundary hT (holomorphicPushforward hp) :=
  rightDerivedBoundary_naturality (hs.shortExact_principalPartsSequence hj he hd) hT φ
    (holomorphicPushforward hp)

end PrincipalPartsNaturalityTests

section HolomorphicOpenTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open HolomorphicOpen
open scoped Oka.Grauert.Locality

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (U : Opens Y)

variable (M : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example [CategoryTheory.Injective M] :
    CategoryTheory.Injective ((functor E (fiberTube hp.continuous U)).obj M) :=
  injective_obj _ _ M

example : (functor F U).PreservesHomology := preservesHomology F U

example (V : Opens U) (s : Sec M (fiberTube hp.continuous (up U V))) :
    action ((directIso hp U).hom.app M) V s = rst M (tube_up hp U V).le s :=
  directIso_hom_apply hp U M V s

example {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (f : M ⟶ N) :
    (functor F U).map (higherDirectImageMap hp 1 f) ≫ (firstIso hp U N).hom =
      (firstIso hp U M).hom ≫ higherDirectImageMap (contMDiff_tubeProjection hp U) 1
        ((functor E (fiberTube hp.continuous U)).map f) :=
  firstIso_naturality hp U f

local notation "Tube" => fiberTube hp.continuous U
local notation "qTube" => contMDiff_tubeProjection hp U

example : (functor F U).obj (holomorphicFirstDirectImage hp) ≅ holomorphicFirstDirectImage qTube :=
  firstStructureIso hp U

example {ι : Type*} (L : LineCocycle F Y ι) (V : Opens U)
    (s : L.sectionsOn (up U V)) (x : V) :
    (show (L.restrict U).sectionsOn V from action (lineIso L U).hom V s).val x =
      s.val (upEquiv F U V x) :=
  lineIso_hom_apply L U V s x

example [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] (V : Opens U)
    (s : (canonicalLine F Y).sectionsOn (up U V)) (x : V) :
    (show (canonicalLine F U).sectionsOn V from action (canonicalIso F U).hom V s).val x =
      s.val (upEquiv F U V x) :=
  canonicalIso_hom_apply F U V s x

variable {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
  (h : S.ShortExact)

attribute [local instance] preservesFiniteLimits_holomorphicPushforward HolomorphicOpen.preservesHomology

example :
    (functor F U).map (rightDerivedBoundary h (holomorphicPushforward hp)) ≫
        (firstIso hp U S.X₁).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E Tube))
          (holomorphicPushforward qTube) :=
  boundary_firstIso hp U h

example (a : S.X₁ ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    (functor F U).map
        (rightDerivedBoundary h (holomorphicPushforward hp) ≫ higherDirectImageMap hp 1 a) ≫
        (firstStructureIso hp U).hom =
      (directIso hp U).hom.app S.X₃ ≫
        rightDerivedBoundary (RightBoundary.map_shortExact h (functor E Tube))
          (holomorphicPushforward qTube) ≫
          higherDirectImageMap qTube 1 ((functor E Tube).map a ≫ (unitIso E Tube).hom) :=
  boundary_firstStructureIso hp U h a

end HolomorphicOpenTests

section LocalResiduePairingTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open
open HolomorphicOpen LineCocycle OpenImage
open scoped Oka.Grauert.Locality

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {A R : LineCocycle ℂ B B}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  {U T : Opens B} {W V : Opens U} {s : A.sectionsOn U} (hs : ∀ y, s.val y ≠ 0)

example (i : T ≤ U) (r : R.sectionsOn T) (b : T) :
    (homOnOfFrame hs i r).val b * s.val (Opens.inclusion i b) = r.val b :=
  homOnOfFrame_mul hs i r b

example (α : Oka.Stein.Open.restrict U A.moduleSheaf ≅ Oka.Stein.Open.restrict U R.moduleSheaf)
    (i : T ≤ U) (t : A.sectionsOn T) (x : T) :
    (show R.sectionsOn T from onSections α.hom i t).val x =
      (isoOfRestrictedModules α).hom.val (Opens.inclusion i x) * t.val x :=
  isoOfRestrictedModules_apply α i t x

variable (ψ : Oka.Stein.Open.restrict W (holomorphicFirstDirectImage
    (contMDiff_tubeProjection hp U)) ≅ Oka.Stein.Open.restrict W (canonicalLine ℂ U).moduleSheaf)

example (x : up U W) : (firstPairing hp ρ hs ψ).val x ≠ 0 :=
  firstPairing_ne_zero hp ρ hs ψ x

example (i : V ≤ W) (r : R.sectionsOn (up U V)) (x : V) :
    (show (canonicalLine ℂ U).sectionsOn V from onSections ψ.hom i
      (action (firstLineIso hp ρ U).hom V r)).val x =
      (firstPairing hp ρ hs ψ).val (upEquiv ℂ U W (Opens.inclusion i x)) *
        s.val x.val * r.val (upEquiv ℂ U V x) :=
  firstPairing_apply hp ρ hs ψ i r x

variable {P : SheafOfModules.{0} (holomorphicStructureSheaf ℂ U)}
  {f : P ⟶ holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)}
  {g : P ⟶ (canonicalLine ℂ U).moduleSheaf}
  (he : Epi ((Oka.Grauert.Locality.resF W _).map f))

example {x : U} (hx : x ∈ W) (ht : x.val ∈ T) (r : R.sectionsOn T) :
    ∃ (V : Opens U) (i : up U V ≤ T), V ≤ W ∧ x ∈ V ∧
      ∃ t : Sec P V, action f V t =
        action (firstLineIso hp ρ U).hom V (R.restrictSections i r) :=
  lift_firstLineIso hp ρ he hx ht r

example (u v : (A.homLine (R.homLine (canonicalLine ℂ B))).sectionsOn (up U W))
    (hu : IsFirstPairing hp ρ s f g u) (hv : IsFirstPairing hp ρ s f g v) : u = v :=
  IsFirstPairing.unique hp ρ hs he hu hv

example (a : LocalResiduePairing hp hpr e φ ρ) :
    Nonempty ((A.restrict (up a.U a.W)).Iso
      ((R.homLine (canonicalLine ℂ B)).restrict (up a.U a.W))) := ⟨⟨a.u,a.ne_zero⟩⟩

example [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
    (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
    (b : B) (Z : Set X) (hz : Z.Finite) :
    ∃ a : LocalResiduePairing hp hpr e φ ρ, b ∈ up a.U a.W ∧
      a.D ⊆ Subtype.val ⁻¹' Zᶜ :=
  exists_localResiduePairing hp hpr e φ ρ c hd hc hg b hz.isClosed (hz.inter_of_left _)

end LocalResiduePairingTests

section PrincipalPartResidueSumTests

open CategoryTheory Oka.Transfer TopologicalSpace LineCocycle
open scoped Topology

example : TauCeti.Contour.residue (fun z : ℂ ↦ 5 / z - 2 / z - 1) 0 = 3 := by
  have he := residue_of_sub_quotients (a := 0)
    (k := fun _ ↦ 1) (r := fun _ ↦ 5) (s := fun _ ↦ 2) (t := fun _ ↦ 1)
    (d := id) (e := id) (u := fun z ↦ 5 / z - 2 / z - 1) analyticAt_const
    analyticAt_const analyticAt_const analyticAt_const analyticAt_id analyticAt_id
    (by simp) (by simp) (Filter.Eventually.of_forall fun z _ _ ↦ by simp)
  norm_num at he
  exact he

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {J Q : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
  {f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ J} [Mono f]
  {g : J ⟶ Q} {h : f ≫ g = 0} (he : (ShortComplex.mk f g h).Exact)

example (x : X) : Function.Injective (moduleStalkMap x f) :=
  injective_moduleStalkMap x f

example {U : Opens X} {x : X} (hx : x ∈ U) (v : HolomorphicFunction E U) :
    stalkEvaluationExtension f x (moduleGerm J hx (action f U v)) = v ⟨x,hx⟩ :=
  stalkEvaluationExtension_germ f hx v

example {x : X} {u v : ∀ y, moduleStalk J y}
    (hu : IsStalkSectionAt u x) (hv : IsStalkSectionAt v x)
    (hh : moduleStalkMap x g (u x) = moduleStalkMap x g (v x)) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞
      (fun y ↦ stalkEvaluationExtension f y (u y) - stalkEvaluationExtension f y (v y)) x :=
  contMDiffAt_stalkEvaluationExtension_sub f he hu hv hh

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {q : ∀ y, moduleStalk Q y} {i : C → X} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

example (z : C) {u d : X → ℂ} {a : ℂ}
    (hp : RepresentsPrincipalPartAt (F := E) f g q id u d a (i z)) :
    RepresentsPrincipalPartAt (F := ℂ) f g q i (u ∘ i) (d ∘ i) a z :=
  hp.comp hi.contMDiffAt

example {z : C} (η : (canonicalLine ℂ C).sections) {u : C → ℂ}
    (hu : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u z) : (scalarForm η u).HolomorphicAt z :=
  scalarForm_holomorphicAt η hu

example [CompactSpace C] [T2Space C]
    {L K : LineCocycle ℂ C C} {s : L.sections} {t : K.sections} {a b : C → ℂ}
    (ha : RepresentsPrincipalParts f g q i s a) (hb : RepresentsPrincipalParts f g q i t b)
    (S T : Finset C) (hS : ∀ z, z ∈ S ↔ s.val z = 0) (hT : ∀ z, z ∈ T ↔ t.val z = 0)
    (hs : ∀ z ∈ S, sectionDifferential s z 1 ≠ 0)
    (ht : ∀ z ∈ T, sectionDifferential t z 1 ≠ 0)
    (η : (canonicalLine ℂ C).sections) :
    ∑ z ∈ S, η.val z * a z / sectionDifferential s z 1 =
      ∑ z ∈ T, η.val z * b z / sectionDifferential t z 1 :=
  RepresentsPrincipalParts.sum_eq he hi ha hb S T hS hT hs ht η

end PrincipalPartResidueSumTests

section CommonResidueLiftTests

open CategoryTheory CategoryTheory.Limits Oka.Transfer Oka.Stein.Open TopologicalSpace
open StructureResolution LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)

example : CategoryTheory.Injective (middle E X) := by infer_instance

example : (ShortComplex.mk (StructureResolution.inclusion E X) (StructureResolution.projection E X)
    (cokernel.condition _)).Exact := StructureResolution.exact E X

example : Epi (StructureResolution.boundary hp) := epi_boundary hp

example {V : Opens B} {b : B} (hb : b ∈ V) (r : Sec (holomorphicFirstDirectImage hp) V) :
    ∃ (U : Opens B) (i : U ≤ V), b ∈ U ∧
      ∃ t : Sec (quotient E X) (fiberTube hp.continuous U),
        action (StructureResolution.boundary hp) U t = rst (holomorphicFirstDirectImage hp) i r :=
  StructureResolution.lift hp hb r

example (b : B) :
    ∃ V : Opens B, b ∈ V ∧ ∃ r : R.sectionsOn V, (∀ z, r.val z ≠ 0) ∧
      ∃ t : Sec (quotient E X) (fiberTube hp.continuous V),
        action (StructureResolution.boundary hp) V t = action ρ.hom V r :=
  exists_frame_lift hp ρ b

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] {hpr : IsProperMap p} {e : E ≃ₗ[ℂ] ℂ × ℂ}
  {A : LineCocycle ℂ B B}
  {φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf}

example (a : LocalResiduePairing hp hpr e φ ρ) {T : Opens B} {b : B} (hb : b ∈ up a.U a.W)
    (ht : b ∈ T) (r : R.sectionsOn T)
    (w : Sec (quotient E X) (fiberTube hp.continuous T))
    (hw : action (StructureResolution.boundary hp) T w = action ρ.hom T r) :
    let q := contMDiff_tubeProjection hp a.U
    letI := a.horizontal.smooth.embeddedAtlas.chartedSpace
    let jD := a.horizontal.smooth.embeddedAtlas.contMDiff_val
    ∃ V : Opens a.U, b ∈ up a.U V ∧ V ≤ a.W ∧ up a.U V ≤ T ∧
      ∃ t : Sec (a.horizontal.parts q) V,
        IsLift (principalPartsInclusion (a.horizontal.smooth.canonicalSection))
          ((a.horizontal.smooth.line).pullbackUnit jD)
          (V := fiberTube q.continuous V) t (sectionFamily (quotient E X) w) := by
  obtain ⟨V,i,j,hv,t,hl,_⟩ := a.exists_common_lift hb ht r w hw
  exact ⟨V,hv,j,i,t,hl⟩

end CommonResidueLiftTests

section PrincipalPartTraceSumTests

open TopologicalSpace CategoryTheory Oka.Transfer Oka.Stein.Open HolomorphicOpen
open StructureResolution LineCocycle

variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {T : Opens X} {V W : Opens T} {x : T}

example (w : Sec ((HolomorphicOpen.functor E T).obj (middle E X)) V) (hx : x ∈ W)
    (i : W ≤ V) :
    liftValue (rst ((HolomorphicOpen.functor E T).obj (middle E X)) i w) x = liftValue w x :=
  liftValue_restrict i w hx

example (g : HolomorphicFunction E V) (hx : x ∈ V) :
    liftValue (V := V) (action ((unitIso E T).inv ≫
      (HolomorphicOpen.functor E T).map (StructureResolution.inclusion E X)) V g) x =
        g ⟨x,hx⟩ := liftValue_inclusion g hx

variable {ι : Type} {L : LineCocycle E T ι} {s : L.sections}
  {q : ∀ y, moduleStalk (quotient E X) y}
  {C : Type*} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  {k : C → T} (hk : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ k)
  {D : Type} [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  {j : D → T} (hj : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j) (hs : IsDefiningSection s (range j))
  (he : Topology.IsClosedEmbedding j)
  (hd : ∀ y, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) j y))
  [T2Space D] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : T → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (hf : ∀ b, ((p ∘ j) ⁻¹' {b}).Finite)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (η : (canonicalLine E T).sections)
  (U : Opens B) (t : (L.pullback hj).sectionsOn (fiberTube (hp.comp hj).continuous U))
  (b : U)
  (hc : ∀ x, p (k x) = b.val) (hin : Function.Injective k)
  (hdi : ∀ x, Function.Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ,E) k x))
  (hdp : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (k x)))
  (hsur : ∀ x, p x = b.val → x ∈ range k)
  (ht : ∀ y, (p ∘ j) y = b.val → modelDifferential ℂ ℂ (p ∘ j) y 1 ≠ 0)

open LineCocycle.IsDefiningSection

example {i : C → X} {η : C → ℂ} {z : ℂ} (h : HasResidueSum q i η z) (a : ℂ) :
    HasResidueSum q i (fun x ↦ a * η x) (a * z) := h.smul a

example [CompactSpace C] [T2Space C] {i : C → X} {η : C → ℂ} {z w : ℂ}
    (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i) (h : HasResidueSum q i η z) (h' : HasResidueSum q i η w) :
    z = w := h.unique hi h'

include hs he hd in
example (v : (L.pullback hj).sectionsOn (fiberTube hj.continuous V))
    (hV : ∀ z, k z ∈ V)
    (hl : IsLift (principalPartsInclusion s) (L.pullbackUnit hj) (V := V) v q) :
    ∃ a : C → ℂ, RepresentsPrincipalParts (StructureResolution.inclusion E X)
      (StructureResolution.projection E X) q (Subtype.val ∘ k) (L.pullbackSections hk s) a := by
  obtain ⟨a,_,ha⟩ := hl.exists_numerator hk hj hs he hd v hV
  exact ⟨a,ha⟩

include hin hsur ht in
example (h : IsLift (principalPartsInclusion s) (L.pullbackUnit hj)
      (V := fiberTube hp.continuous U) t q) :
    HasResidueSum q (Subtype.val ∘ k) (fiberOneForm e hp hk hc hdi hdp η).val
      ((show (canonicalLine ℂ B).sectionsOn U from
        action (principalPartsTrace hj hs e he hd hp hpr hf η) U t).val b) :=
  h.hasResidueSum_trace hk hj hs he hd hp hpr hf e η U t b hc hin hdi hdp hsur ht

end PrincipalPartTraceSumTests

section EllipticImageDualityTests

open TopologicalSpace CategoryTheory Oka.Stein.Open Oka.Transfer LineCocycle StructureResolution

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {A R : LineCocycle ℂ B B}
  (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  (a a' : LocalResiduePairing hp hpr e φ ρ) {b : B}

example (U : Opens B) (u : U)
    (h : ∀ x, p x = u.val → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (x : ↥(p ⁻¹' {u.val})) :
    let F := regularFiberAtlas e hp u.val h
    letI := F.chartedSpace
    fiberJacobian e (fiberToTube hp u) (tubeProjection hp.continuous U) x =
      fiberJacobian e (Subtype.val : ↥(p ⁻¹' {u.val}) → X) p x := by
    let F := regularFiberAtlas e hp u.val h
    let := F.chartedSpace
    exact fiberJacobian_fiberToTube hp u F.contMDiff_val e x

include hpr in
example {q : ∀ y, moduleStalk (quotient E X) y}
    {h : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}
    {z w : ℂ} (hz : HasFiberResidue hp e φ.hom q b h z)
    (hw : HasFiberResidue hp e φ.hom q b h w) : z = w :=
  hz.unique (hpr.isCompact_preimage isCompact_singleton) hw

example (hb : b ∈ up a.U a.W) (hb' : b ∈ up a'.U a'.W) :
    a.u.val ⟨b,hb⟩ = a'.u.val ⟨b,hb'⟩ := a.agree a' hb hb'

example (h : ∀ c : B, ∃ d : LocalResiduePairing hp hpr e φ ρ, c ∈ up d.U d.W) :
    ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
      ∀ (d : LocalResiduePairing hp hpr e φ ρ) (v : up d.U d.W),
        f.hom.val v.val = d.u.val v :=
  LocalResiduePairing.existsUnique_iso hp hpr e φ ρ h

variable [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

example : ∃! f : A.Iso (R.homLine (canonicalLine ℂ B)),
    ∀ (d : LocalResiduePairing hp hpr e φ ρ) (v : up d.U d.W),
      f.hom.val v.val = d.u.val v :=
  existsUnique_elliptic_residue_iso hp hpr e c hd hc hg φ ρ

include φ ρ in
example : Nonempty (A.Iso (R.homLine (canonicalLine ℂ B))) :=
  elliptic_residue_iso hp hpr e c hd hc hg φ ρ

include ρ in
example : Nonempty ((R.homLine (canonicalLine ℂ B)).moduleSheaf ≅
    (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) :=
  elliptic_canonicalImage_of_firstImage hp hpr e c hd hc hg ρ

example : ∃ L : LineCocycle ℂ B B, Nonempty (L.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
    Nonempty ((L.homLine (canonicalLine ℂ B)).moduleSheaf ≅
      (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf) :=
  exists_elliptic_image_duality hp hpr e c hd hc hg

end EllipticImageDualityTests

section EllipticDualFormulaTests

open LineCocycle CurveDivisor CategoryTheory
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space B] [PreconnectedSpace X] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  (c : B) (hd : ∀ x, p x = c → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)

include hpr hc hg

example {A R : LineCocycle ℂ B B}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    Nontrivial ((A.pullback hp).cohomology 2) ∧
      Nontrivial (((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X)) :=
  elliptic_image_nonvanishing hp hpr e c hd hc hg φ ρ

example {ι : Type*} (L : LineCocycle ℂ B ι) :
    Nonempty ((L.pullback hp).Hom (canonicalLine E X) ≃ₗ[ℂ]
      Module.Dual ℂ ((L.pullback hp).cohomology 2)) :=
  L.elliptic_pullback_duality hp hpr e c hd hc hg

example : Nonempty ((canonicalLine E X).sections ≃ₗ[ℂ] Module.Dual ℂ (holomorphicCohomology E X 2)) :=
  elliptic_structure_duality hp hpr e c hd hc hg

example : plurigenus E X 1 = finrank ℂ (holomorphicCohomology E X 2) :=
  plurigenus_one_eq_finrank_second_of_elliptic hp hpr e c hd hc hg

omit hpr hc hg in
example {A : LineCocycle ℂ B B}
    (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
    (s : A.sections) (x : X) :
    (directSectionsEquiv hp φ s).val x = (evaluationHom hp φ.hom).val x * s.val (p x) :=
  directSectionsEquiv_apply hp φ s x

variable [CompactSpace X] (hm : IsRelativelyMinimal E p)

omit hpr
include hm

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hs : Function.Surjective p) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
      (ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
      ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom := by
  obtain ⟨φ,ψ,he,_⟩ := elliptic_formula_of_firstImage hp e c hd hc hg hm ρ hs
  exact ⟨φ,ψ,he⟩

example : ∃ (hs : Function.Surjective p) (R : LineCocycle ℂ B B),
    Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
    structureEulerChar E X = -R.degree ∧
    let A := R.homLine (canonicalLine ℂ B)
    A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
    ∀ k : ℕ, Nonempty ((roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
      (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
      plurigenus E X k = finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections := by
  obtain ⟨hs,R,hR,hχ,hA,_,_,_,_,h⟩ := exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm
  exact ⟨hs,R,hR,hχ,hA,h⟩

end EllipticDualFormulaTests

section EllipticGeometricOrderTests

open Function LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)

example (k : ℕ) :
    commonDenominator (multipleFiberCorrection hp hs) ∣ k ↔
      ∀ b, fiberMultiplicity hp hs b ∣ k :=
  commonDenominator_multipleFiberCorrection_dvd_iff hp hs k

example :
    ellipticDegree hp hs =
      2 * (curveGenus B : ℚ) - 2 + (structureEulerChar E X : ℚ) +
        ∑ b ∈ (finite_multipleFiberValues hp hs).toFinset,
          (1 - (fiberMultiplicity hp hs b : ℚ)⁻¹) :=
  ellipticDegree_eq_sum hp hs

include hc hg hm

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (k : ℕ) (hk : 0 < k) :
    let A := R.homLine (canonicalLine ℂ B)
    ∃ ψ : (roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
        (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf,
      (∀ x, (evaluationHom hp ψ.hom).val x ≠ 0) ↔ ∀ b, fiberMultiplicity hp hs b ∣ k := by
  obtain ⟨ψ,_,hψ⟩ := exists_elliptic_power_evaluation hp e c hd hc hg hm hs ρ k
  exact ⟨ψ,hψ hk⟩

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp) :
    canonicalOrder E X = (finite_multipleFiberValues hp hs).toFinset.lcm
      (fiberMultiplicity hp hs) * orderOf
        (clearedLine (R.homLine (canonicalLine ℂ B)) (multipleFiberCorrection hp hs)).picardClass :=
  elliptic_canonicalOrder_lcm hp e c hd hc hg hm hs ρ

example (b : B) : fiberMultiplicity hp hs b ∣ canonicalOrder E X :=
  fiberMultiplicity_dvd_canonicalOrder_of_elliptic hp e c hd hc hg hm hs b

example : kodairaDimension E X = 0 ↔ (canonicalLine E X).IsTorsion :=
  kodairaDimension_eq_zero_iff_elliptic hp e c hd hc hg hm

example : kodairaDimension E X = 1 ↔ 0 < ellipticDegree hp hs :=
  kodairaDimension_eq_one_iff_elliptic hp e c hd hc hg hm hs

example (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if canonicalOrder E X ∣ k then 1 else 0 :=
  plurigenus_of_ellipticDegree_zero hp e c hd hc hg hm hs hz k

example (hb : curveGenus B = 0) (k : ℕ) :
    plurigenus E X k =
      (roundedDegree (multipleFiberCorrection hp hs) (structureEulerChar E X - 2) k + 1).toNat :=
  plurigenus_of_elliptic_genus_zero hp e c hd hc hg hm hs hb k

open scoped Classical in
example (hb : curveGenus B = 0) (hz : ellipticDegree hp hs = 0) (k : ℕ) :
    plurigenus E X k = if ∀ b, fiberMultiplicity hp hs b ∣ k then 1 else 0 :=
  plurigenus_of_elliptic_genus_zero_of_degree_zero hp e c hd hc hg hm hs hb hz k

end EllipticGeometricOrderTests

section EllipticOrbifoldTests

open Function LineCocycle CategoryTheory CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)
  (hs : Surjective p)

example {b : ℕ} (h : (b : ℤ) = 2 * (curveGenus B : ℤ) + structureEulerChar E X) :
    ellipticDegree hp hs = orbifoldDegree b (multipleFiberList hp hs) :=
  ellipticDegree_eq_orbifoldDegree hp hs h

example (h : 0 ≤ 2 * (curveGenus B : ℤ) + structureEulerChar E X)
    (hz : ellipticDegree hp hs = 0) (a : B) : fiberMultiplicity hp hs a ∣ 12 :=
  (commonDenominator_multipleFiberCorrection_dvd_iff hp hs 12).mp
    (commonDenominator_dvd_twelve_of_ellipticDegree_zero hp hs h hz) a

include hc hg hm

example : kodairaDimension E X ≤ 1 := kodairaDimension_le_one_of_elliptic hp e c hd hc hg hm

example {k : ℕ} (hk : 0 < k) {f : X → ℂ} (hf : f ∈ canonicalPower E X (k : ℤ))
    (hf' : f ≠ 0) {x : X} (hx : f x = 0) : kodairaDimension E X = 1 :=
  kodairaDimension_eq_one_of_elliptic_vanishing hp e c hd hc hg hm hk hf hf' hx

example (hb : curveGenus B = 0) :
    kodairaDimension E X = 0 ↔ ((canonicalLine E X).power 12).IsTrivial := by
  let f := IsEllipticFibration.of_regularFiber hp hp.continuous.isProperMap (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg
  exact f.kodairaDimension_eq_zero_iff_twelfth_power hm hb

example (hb : curveGenus B = 0) :
    kodairaDimension E X = ⊥ ↔ plurigenus E X 12 = 0 := by
  let f := IsEllipticFibration.of_regularFiber hp hp.continuous.isProperMap (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg
  exact f.kodairaDimension_eq_bot_iff_plurigenus_twelve hm hb

example (hb : curveGenus B = 0) :
    kodairaDimension E X = 1 ↔
      ∃ f ∈ canonicalPower E X 12, f ≠ 0 ∧ ∃ x, f x = 0 := by
  let f := IsEllipticFibration.of_regularFiber hp hp.continuous.isProperMap (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg
  exact f.kodairaDimension_eq_one_iff_twelfth_vanishing hm hb

example (hb : curveGenus B = 0) (hχ : structureEulerChar E X = 0)
    (hl : (multipleFiberList hp hs).Perm [2, 4, 4]) : canonicalOrder E X = 4 := by
  have hk : kodairaDimension E X = 0 :=
    (kodairaDimension_eq_zero_iff_multipleFiberList hp e c hd hc hg hm hs hb hχ.ge).mpr
      (.inr (.inr ⟨hχ,.inr (.inr (.inl hl))⟩))
  have hz := ellipticDegree_eq_zero_of_kodairaDimension_zero hp e c hd hc hg hm hs hk
  rw [canonicalOrder_of_elliptic_genus_zero hp e c hd hc hg hm hs hb hz,
    commonDenominator_of_multipleFiberList hp hs hl]
  decide

example (hb : curveGenus B = 0) (hχ : 0 ≤ structureEulerChar E X) (k : ℕ) :
    plurigenus E X k =
      (roundedOrbifoldDegree (structureEulerChar E X).toNat (multipleFiberList hp hs) k + 1).toNat :=
  plurigenus_eq_roundedOrbifoldDegree_of_elliptic hp e c hd hc hg hm hs hb hχ k

example (hb : 2 ≤ curveGenus B) (hχ : 0 ≤ structureEulerChar E X) :
    kodairaDimension E X = 1 :=
  (kodairaDimension_eq_one_iff_elliptic_of_pos_genus hp e c hd hc hg hm hs (by omega) hχ).mpr
    (.inl hb)

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hb : curveGenus B = 1) (hu : multipleFiberValues hp hs = ∅) :
    canonicalOrder E X = orderOf R.picardClass :=
  canonicalOrder_of_elliptic_base_no_multiples hp e c hd hc hg hm hs ρ hb hu

example {R : LineCocycle ℂ B B} (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
    (hb : curveGenus B = 1) (hχ : structureEulerChar E X = 0)
    (hu : multipleFiberValues hp hs = ∅) : kodairaDimension E X = 0 ↔ R.IsTorsion := by
  simpa only [hb,hχ,hu,true_and] using
    kodairaDimension_eq_zero_iff_elliptic_of_pos_genus hp e c hd hc hg hm hs ρ (by omega) hχ.ge

end EllipticOrbifoldTests

section PencilIntersectionTests

open LineCocycle

variable {E X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {A : LineCocycle E X ι} {s t : A.sections} (D : IsCompactDivisor s)
  (d : finrank ℂ E = 2)

include D d in
example (M : LineCocycle E X ι) :
    M.intersectionNumber d A + 1 - arithmeticGenus s +
      finrank ℂ (M.cohomology 1) - finrank ℂ ((A.homLine M).cohomology 1) ≤
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections :=
  D.intersectionNumber_le_section_difference d M

include D d in
example {r : ℤ} (hsq : 0 ≤ A.intersectionNumber d A)
    (hb : ∀ {κ : Type} (M : LineCocycle E X κ),
      (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤ r) :
    (canonicalLine E X).intersectionNumber d A = 0 :=
  D.intersectionNumber_eq_zero_of_section_bound d hsq hb _

variable (h : ∀ j : ↥(divisorComponents s), ∀ {κ : Type} (M : LineCocycle E X κ),
      ∀ v : M.sections, (∃ x ∈ j.val, v.val x ≠ 0) →
        ∀ u : M.sections, ∃ c : ℂ, ∀ x ∈ j.val, u.val x = c * v.val x)

include D h in
example (M : LineCocycle E X ι) :
    (finrank ℂ M.sections : ℤ) - finrank ℂ (A.homLine M).sections ≤
      ∑ᶠ j : ↥(divisorComponents s), (D.weight j : ℤ) :=
  D.finrank_sub_le_sum_weight h M

include D d h in
example (ht : ∀ j : ↥(divisorComponents s), ∃ x ∈ j.val, t.val x ≠ 0)
    (x : X) (hx : s.val x = 0) : t.val x ≠ 0 := by
  intro hz
  have hm : x ∈ commonZeros s t := ⟨hx, hz⟩
  rw [D.commonZeros_eq_empty_of_proportional d h ht] at hm
  exact hm.elim

end PencilIntersectionTests

section MeromorphicFieldTests

open Filter Function holomorphicGerms
open scoped Topology

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] (x : M)

example : UniqueFactorizationMonoid (holomorphicGerms E x) := inferInstance

example (F : meromorphicFunctions E M) :
    ∃ f g : M → ℂ, ∀ᶠ y in 𝓝 x, ComplexGeometry.MeromorphicFunction.ReducedAt E F.val f g y :=
  ComplexGeometry.MeromorphicFunction.exists_reduced_representatives F x

-- The denominator of the reciprocal vanishes at the origin.
example : ∃ F : meromorphicFunctions ℂ ℂ,
    ComplexGeometry.MeromorphicFunction.RepresentsAt ℂ F.val 1 id 0 := by
  let u := fun z : ℂ ↦ toFraction ℂ z 1 / toFraction ℂ z (ofFun contMDiffAt_id)
  have h (z : ℂ) : ComplexGeometry.MeromorphicFunction.RepresentsAt ℂ u 1 id z := by
    refine ⟨contMDiffAt_const, contMDiffAt_id, ?_, rfl⟩
    rw [Ne, ofFun_eq_zero_iff]
    intro he
    obtain rfl : z = 0 := he.self_of_nhds
    have ht : ∀ᶠ y in 𝓝[≠] (0 : ℂ), y = 0 := he.filter_mono nhdsWithin_le_nhds
    obtain ⟨y, hy, hne⟩ := (ht.and self_mem_nhdsWithin).exists
    exact hne hy
  exact ⟨⟨u, fun _ ↦ ⟨1, id, Eventually.of_forall h⟩⟩, h 0⟩

example [PreconnectedSpace M] (F G : meromorphicFunctions E M)
    (he : F.val x = G.val x) : F = G :=
  meromorphicFunctions.injective_germ (E := E) x he

variable [ConnectedSpace M]

example : Field (meromorphicFunctions E M) := inferInstance

example (F : meromorphicFunctions E M) : (F⁻¹).val x = (F.val x)⁻¹ :=
  map_inv₀ (meromorphicFunctions.germ E x) F

example : Injective (algebraMap ℂ (meromorphicFunctions E M)) :=
  meromorphicFunctions.injective_constants E M

example (h : algebraicDimension E M = 1) :
    ∃ F : meromorphicFunctions E M, ∀ c : ℂ, F ≠ algebraMap ℂ (meromorphicFunctions E M) c :=
  exists_nonconstant_meromorphicFunction E M (by rw [h]; exact one_ne_zero)

end MeromorphicFieldTests

section PencilBasePointTests

open LineCocycle holomorphicGerms

variable {E X : Type} {ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {A : LineCocycle E X ι} {s t : A.sections}

example (F : meromorphicFunctions E X) :
    ∃ (L : LineCocycle E X X) (u v : L.sections) (hv : Dense {x | v.val x ≠ 0}),
      meromorphicQuotient u v hv = F ∧
      ∀ x, IsRelPrime (sectionGerm u x) (sectionGerm v x) :=
  exists_reduced_sections F

example (ht : Dense {x | t.val x ≠ 0}) (c : ℂ) :
    meromorphicQuotient s t ht = algebraMap ℂ (meromorphicFunctions E X) c ↔ s = c • t :=
  meromorphicQuotient_eq_constant_iff ht c

example (ht : Dense {x | t.val x ≠ 0}) {x : X} (hsx : s.val x = 0) (htx : t.val x ≠ 0) :
    ∃ g : holomorphicGerms E x, toFraction E x g = (meromorphicQuotient s t ht).val x ∧
      value g = 0 := by
  obtain ⟨g, he, hg⟩ := exists_germ_meromorphicQuotient s t ht htx
  exact ⟨g, he, by rw [hg, hsx, zero_div]⟩

variable [ConnectedSpace X] (ha : algebraicDimension E X ≤ 1)
  {K : LineCocycle E X κ} {v : K.sections}

include ha in
example (hs : s ≠ 0) (ht : t ≠ 0) (hv : v ≠ 0) (u : K.sections) :
    ∃ Z : Set ℂ, Z.Finite ∧
      ∀ x, s.val x = 0 → t.val x ≠ 0 → v.val x ≠ 0 → u.val x / v.val x ∈ Z :=
  finite_ratios_along_zero ha hs ht hv u

include ha in
example {C : Set X} (hC : IsIrreducibleAnalyticSubset E C)
    (hs : s ≠ 0) (hz : ∀ x ∈ C, s.val x = 0)
    (ht : ∃ x ∈ C, t.val x ≠ 0) (hv : ∃ x ∈ C, v.val x ≠ 0) (u : K.sections) :
    ∃ c : ℂ, ∀ x ∈ C, u.val x = c * v.val x :=
  proportional_on_pencil_member ha hs hC hz ht hv u

variable [T2Space X] [CompactSpace X] (d : finrank ℂ E = 2)

include ha d

example (hs : s ≠ 0) (hf : (commonZeros s t).Finite) :
    (canonicalLine E X).intersectionNumber d A = 0 :=
  intersectionNumber_eq_zero_of_pencil d ha hs hf _

example (h : ∀ x, IsRelPrime (sectionGerm s x) (sectionGerm t x)) :
    commonZeros s t = ∅ :=
  commonZeros_eq_empty_of_isRelPrime d ha h

example (F : meromorphicFunctions E X) :
    ∃ (L : LineCocycle E X X) (u v : L.sections) (hv : Dense {x | v.val x ≠ 0}),
      meromorphicQuotient u v hv = F ∧ commonZeros u v = ∅ :=
  exists_sections_without_commonZeros d ha F

end PencilBasePointTests

section AlgebraicPencilTests

open LineCocycle RiemannSphere Function
open scoped RiemannSphere

variable {E X : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] {A : LineCocycle E X ι}
  (s t : A.sections) (h : commonZeros s t = ∅)

example (x : X) : pencilMap s t h x = infinity ↔ t.val x = 0 :=
  pencilMap_eq_infinity_iff s t h

example (x : X) (c : ℂ) : pencilMap s t h x = ↑c ↔ s.val x = c * t.val x :=
  pencilMap_eq_coe_iff s t h c

example : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (pencilMap s t h) := contMDiff_pencilMap s t h

variable [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : finrank ℂ E = 2)
  (ha : algebraicDimension E X = 1)

example (ht : t ≠ 0) (hn : ∀ c : ℂ, s ≠ c • t) : Surjective (pencilMap s t h) :=
  surjective_pencilMap s t h ht hn

include d ha in
example : ∃ f : X → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f ∧ Surjective f :=
  exists_sphere_map_of_algebraicDimension_one d ha

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {p : X → B} {q : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (hc : ∀ z, IsConnected (p ⁻¹' {z}))

include ha hc

include d in
example (b : B) : arithmeticGenus (fiberDivisorSection hp b) = 1 :=
  arithmeticGenus_fiber_eq_one_of_algebraicDimension_le_one hp b ha.le hc d

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e hp b hd).genus = 1 :=
  genus_regularFiber_eq_one_of_algebraicDimension_le_one hp b ha.le hc e hd

include d hp hq

example : ∃! g : B → C, ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g ∧ g ∘ p = q :=
  existsUnique_curve_factor_of_algebraicDimension_le_one hp ha.le hq d hc

example (ht : ∀ z, IsConnected (q ⁻¹' {z})) :
    ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x :=
  existsUnique_curve_equiv_of_algebraicDimension_le_one hp ha.le hq d hc ht

end AlgebraicPencilTests

section PuncturedDiscRootTests

open ComplexGeometry.UpperDisc Function

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]
  [PathConnectedSpace X] [LocallyPathConnectedSpace X]

example {q : Y → B} {p : C(X,B)} (hq : IsCoveringMap q) (hp : HasLocalProducts p)
    {x : X} {y : Y} (he : q y = p x)
    (hl : (FundamentalGroup.map p x).range =
      (FundamentalGroup.mapOfEq ⟨q,hq.continuous⟩ he).range) :
    ∃ r : C(X,Y), r x = y ∧ q ∘ r = p ∧ IsPathConnected (r ⁻¹' {y}) :=
  hp.exists_lift_with_pathConnected_fiber hq he hl

example : IsCoveringMap (UpperDisc.power (show 0 < 3 by decide)) := covering_power (by decide)

example (y : disc) :
    Nat.card {x : disc // UpperDisc.power (show 0 < 3 by decide) x = y} = 3 :=
  card_fiber_power (by decide) y

example (x : upper) : Infinite {z : upper // proj z = proj x} := infinite_fiber_proj x

example {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    {x : X} (hx : f x = proj start) : 0 < (FundamentalGroup.map f x).range.index :=
  index_pos_of_proper_open hp ho hx

example {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), UpperDisc.power hn ∘ r = f ∧
      Surjective r ∧ ∃ y, IsPathConnected (r ⁻¹' {y}) :=
  exists_root_of_local_products hp ho hs hl

end PuncturedDiscRootTests

section ConnectedDiscRootTests

open Function TopologicalSpace ComplexGeometry.UpperDisc

variable {X Y B : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace B]

example [T2Space B] [LocallyCompactSpace B] {f : X → B} (hf : Continuous f)
    {U : Opens B} (hU : (U : Set B) ⊆ range f) (hp : IsProperMap (Set.rangeFactorization f)) :
    IsProperMap (tubeProjection hf U) :=
  isProperMap_tubeProjection_of_subset_range hf hU hp

example {r : C(X,Y)} {q : C(Y,B)} {a b : Y} (hq : IsCoveringMap q)
    (hp : HasLocalProducts (q.comp r)) (γ : Path a b) (ha : IsPathConnected (r ⁻¹' {a})) :
    IsPathConnected (r ⁻¹' {b}) :=
  isPathConnected_fiber_of_covered_path hq hp γ ha

example [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {f : C(X,disc)} (hp : IsProperMap f) (ho : IsOpenMap f)
    (hs : Surjective f) (hl : HasLocalProducts f) :
    ∃ (n : ℕ) (hn : 0 < n) (r : C(X,disc)), UpperDisc.power hn ∘ r = f ∧
      ∀ y, IsPathConnected (r ⁻¹' {y}) :=
  exists_root_with_pathConnected_fibers hp ho hs hl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {g : X → ℂ}
  (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)

include hg

example (hd : Dense {x | g x ≠ 0}) {f : X → ℂ}
    (hf : ∀ y, g y ≠ 0 → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧ ‖f y‖ ≤ 1) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧ ∀ y, g y ≠ 0 → F y = f y :=
  existsUnique_extension_of_bounded_dense hg hd hf

example {U : Opens X} (hd : Dense (U : Set X)) (hU : ∀ x, x ∈ U ↔ g x ≠ 0)
    {r : U → ℂ} (hr : Continuous r) (hb : ∀ x, ‖r x‖ ≤ 1)
    (he : ∀ x : U, r x ^ 2 = g x.val) :
    ∃! F : X → ℂ, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x : U, F x.val = r x) ∧ ∀ x, F x ^ 2 = g x :=
  existsUnique_extension_of_continuous_root hg hd hU (by decide) hr hb he

example [T2Space X] [PreconnectedSpace X] (hr : range g = Metric.ball (0 : ℂ) 1)
    (hp : IsProperMap (Set.rangeFactorization g)) (hz : IsConnected (g ⁻¹' {0}))
    (hd : ∀ x, g x ≠ 0 → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∃ (n : ℕ) (F : X → ℂ), 0 < n ∧ ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ F ∧
      (∀ x, F x ^ n = g x) ∧ range F = Metric.ball (0 : ℂ) 1 ∧
      ∀ w, IsPreconnected (F ⁻¹' {w}) :=
  exists_connected_root hg hr hp hz hd

end ConnectedDiscRootTests

section FiberComponentSpaceTests

open Function TopologicalSpace FiberComponentSpace

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] (p : X → B)

example (x : X) :
    project p ⁻¹' {project p x} = connectedComponentIn (p ⁻¹' {p x}) x :=
  fiber_project p x

example : base p ∘ project p = p := rfl

example (z : FiberComponentSpace p) : IsConnected (project p ⁻¹' {z}) :=
  isConnected_fiber_project p z

example (b : B) : Nat.card ↥(base p ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) :=
  card_fiber_base p b

example (hp : IsProperMap p) (b : B) [LocallyConnectedSpace ↥(p ⁻¹' {b})] :
    (base p ⁻¹' {b}).Finite := finite_fiber_base p b hp

example [T2Space X] (hp : IsProperMap p) (hl : ∀ b, LocallyConnectedSpace ↥(p ⁻¹' {b})) :
    IsProperMap (project p) := isProperMap_project hp hl

example [T2Space X] (hp : IsProperMap p) (hl : ∀ b, LocallyConnectedSpace ↥(p ⁻¹' {b})) :
    T2Space (FiberComponentSpace p) := FiberComponentSpace.t2Space hp hl

example {U : Opens X} (hs : project p ⁻¹' (project p '' (U : Set X)) = (U : Set X))
    {g : U → ℂ} (hg : Continuous g) (hc : ∀ w, IsPreconnected (g ⁻¹' {w}))
    (he : ∀ x y : U, g x = g y → p x.val = p y.val)
    (hf : ∀ x : U, (g '' {y : U | p y.val = p x.val}).Finite) (x y : U) :
    project p x.val = project p y.val ↔ g x = g y :=
  project_eq_iff_of_finite_image hs hg hc he hf x y

end FiberComponentSpaceTests

section SteinFactorizationCurveTests

open Function TopologicalSpace FiberComponentSpace

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hpr : IsProperMap p) (ho : IsOpenMap p)

example (b : B) : LocallyConnectedSpace ↥(p ⁻¹' {b}) :=
  locallyConnectedSpace_fiber hp b

variable [T2Space X]

example (z : FiberComponentSpace p) :
    ∃ a : OpenPartialHomeomorph (FiberComponentSpace p) ℂ,
      z ∈ a.source ∧ IsCurveQuotientChart E (project p) a :=
  exists_quotient_chart hp hpr ho z

example : IsOpenMap (project p) := isOpenMap_project hp hpr ho

example : T2Space (FiberComponentSpace p) :=
  FiberComponentSpace.t2Space hpr (locallyConnectedSpace_fiber hp)

example :
    ∃ _ : ChartedSpace ℂ (FiberComponentSpace p), IsManifold 𝓘(ℂ) ∞ (FiberComponentSpace p) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (base p) :=
  exists_curve_atlas hp hpr ho

example [ConnectedSpace X] (hs : Surjective p) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C) (q : X → C) (r : C → B),
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r ∧ r ∘ q = p ∧
      (∀ c, IsConnected (q ⁻¹' {c})) ∧ (∀ b, (r ⁻¹' {b}).Finite) ∧
      ∀ b, Nat.card ↥(r ⁻¹' {b}) = Nat.card (ConnectedComponents ↥(p ⁻¹' {b})) := by
  obtain ⟨C,t,c,_,_,_,_,q,r,hq,hr,he,_,_,_,_,hc,hf,hcount⟩ :=
    exists_stein_factorization_curve hp hpr hs
  exact ⟨C,t,c,q,r,hq,hr,he,hc,hf,hcount⟩

end SteinFactorizationCurveTests

section AlgebraicDimensionOneTests

open Function LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 1)

include d ha in
example : IsEllipticSurface E X :=
  isEllipticSurface_of_algebraicDimension_one d ha

include d ha in
example :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), IsProperMap p ∧ Surjective p ∧
      (∀ b, IsConnected (p ⁻¹' {b})) ∧
      ∃ S : Set B, S.Finite ∧ Dense Sᶜ ∧ ∀ b ∉ S, ∃ (e : E ≃ₗ[ℂ] ℂ × ℂ)
        (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        (regularFiberAtlas e hp b hd).genus = 1 := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,h⟩ := exists_ellipticFibration_of_algebraicDimension_one d ha
  obtain ⟨e,_⟩ := h.regular_genus
  obtain ⟨S,hS,hD,hg⟩ := h.off_finite e
  refine ⟨B,t,c,m,hT,hK,hC,hn,p,h.holomorphic,h.proper,h.surjective,h.connected,S,hS,hD,?_⟩
  intro b hb
  obtain ⟨hd,_,he⟩ := hg b hb
  exact ⟨e,hd,he⟩

include ha in
example (hm : IsMinimalSurface E X) :
    ∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B) (h : IsEllipticFibration E p) (R : LineCocycle ℂ B B),
        IsRelativelyMinimal E p ∧ Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage h.holomorphic) ∧
        structureEulerChar E X = -R.degree := by
  obtain ⟨B,t,c,m,hT,hK,hC,hn,p,h,hr,_,R,hR,hχ,_⟩ :=
    hm.exists_elliptic_formula_of_algebraicDimension_one ha
  exact ⟨B,t,c,m,hT,hK,hC,hn,p,h,R,hr,hR,hχ⟩

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : X → B}

variable (h : IsEllipticFibration E p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B)

example : Surjective p := h.surjective

example : ∃ (c : B) (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
    IsConnected (p ⁻¹' {c}) ∧ (regularFiberAtlas e h.holomorphic c hd).genus = 1 :=
  h.exists_regularFiber_of_equiv e

example (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularFiberAtlas e h.holomorphic b hd).genus = 1 :=
  h.genus_eq_one e b hd

example : arithmeticGenus (fiberDivisorSection h.holomorphic b) = 1 :=
  h.arithmeticGenus_eq_one b

example (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (hd : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularFiberAtlas e hp b hd).genus = 1) :
    IsEllipticFibration E p :=
  IsEllipticFibration.of_regularFiber hp hpr (by simpa [finrank_prod] using e.finrank_eq) b hd hc hg

include ha h in
example : IsRelativelyMinimal E p ↔ IsMinimalSurface E X :=
  h.isRelativelyMinimal_iff_of_algebraicDimension_le_one ha.le

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C] {q : X → C}

include ha h in
example (h' : IsEllipticFibration E q) : ∃! φ : B ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ C, ∀ x, φ (p x) = q x :=
  h.existsUnique_equiv ha.le h'

end AlgebraicDimensionOneTests

section VerticalFieldTests

open Function LineCocycle CategoryTheory

example :
    surfaceVector (LinearEquiv.refl ℂ (ℂ × ℂ)) (LinearMap.fst ℂ ℂ ℂ) = (0,-1) := by
  simp [surfaceVector_apply]

example :
    surfaceVector (LinearEquiv.refl ℂ (ℂ × ℂ)) (LinearMap.snd ℂ ℂ ℂ) = (1,0) := by
  simp [surfaceVector_apply]

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {x : X} {i j : κ} (hi : p x ∈ R.domain i)

include hi

example : IsHolomorphicVectorFieldAt (verticalField hp hs R U hU e i) x :=
  holomorphic_verticalField hp hs R U hU e hi

example : modelDifferential E ℂ p x (verticalField hp hs R U hU e i x) = 0 :=
  modelDifferential_verticalField hp hs R U hU e hi

example (hj : p x ∈ R.domain j) :
    R.factor i j (p x) • verticalField hp hs R U hU e j x = verticalField hp hs R U hU e i x := by
  rw [verticalField_change hp hs R U hU e hi hj,smul_smul,
    mul_inv_cancel₀ (R.factor_ne_zero hi hj),one_smul]

example (h : ¬ Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x)) :
    verticalField hp hs R U hU e i x = 0 :=
  Classical.byContradiction fun hn ↦ h ((verticalField_ne_zero_iff hp hs R U hU e hi).mp hn)

example (h : Surjective (sectionDifferential (primitiveFiberSection hp hs (p x)) x)) :
    verticalField hp hs R U hU e i x ≠ 0 :=
  (verticalField_ne_zero_iff hp hs R U hU e hi).mpr h

omit hi in
example [T2Space X] [CompactSpace B] [ConnectedSpace B]
    (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    ∃ (L : LineCocycle ℂ B B)
      (u : ((L.homLine (canonicalLine ℂ B)).pullback f.holomorphic).Hom (canonicalLine E X)),
      Nonempty (L.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic) ∧
      structureEulerChar E X = -L.degree ∧ IsPrimitiveCorrection f.holomorphic f.surjective u :=
  f.exists_vertical_form hm

end VerticalFieldTests

section VerticalPeriodTests

open Function LineCocycle Filter
open scoped NNReal Topology

example {W : ℂ → ℂ} (h : LipschitzOnWith 1 W Set.univ)
    {γ : ℝ → ℂ} {z : ℂ} (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (z * W (γ t)) t)
    (he : γ 1 = γ 0) (hz : z ≠ 0) (hn : W (γ 0) ≠ 0) :
    1 ≤ ‖z‖ := by
  simpa using one_le_norm_mul_of_return h (z := z) (γ := γ) (mapsTo_univ _ _) hd he hz hn

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {i : κ} {b : B} (hi : b ∈ R.domain i)

example {v : X → E} {a : X} (hv : IsHolomorphicVectorFieldAt v a) (ha : v a = 0) :
    ∀ᶠ x in 𝓝 a, ∀ γ : ℂ → X, IsHolomorphicTrajectory v γ → γ 0 = x →
      (∀ w : ℂ, ∃ z : ℂ, ‖z‖ ≤ 1 ∧ γ z = γ w) → v x = 0 :=
  hv.eventually_stationary ha zero_le_one

include hi in
example : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b,
    (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
    ∀ γ : ℂ → X, IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ →
      p (γ 0) = c → ∀ z : ℂ, z ≠ 0 → γ z = γ 0 → δ ≤ ‖z‖ :=
  exists_vertical_period_bound hp hs R U hU e hi

include hi in
example (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (hb : ∀ᶠ c in 𝓝 b,
      (∀ y, p y = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y)) →
      ∀ x, p x = c → ∃ γ : ℂ → X,
        IsHolomorphicTrajectory (verticalField hp hs R U hU e i) γ ∧ γ 0 = x ∧
          ∀ v ∈ L, Periodic γ v) :
    IsDefiningSection (primitiveFiberSection hp hs b) (p ⁻¹' {b}) := by
  apply isDefiningSection_primitiveFiber_of_periods hp hs R U hU e hi L (M := 1)
  filter_upwards [hb] with c hc
  intro hd x hx
  obtain ⟨γ,hγ,he,hper⟩ := hc hd x hx
  exact ⟨γ,1,hγ,he,one_ne_zero,by simp,fun v hv ↦ by simpa using hper v hv⟩

example (hm : fiberMultiplicity hp hs b = 1)
    (h : IsDefiningSection (primitiveFiberSection hp hs b) (p ⁻¹' {b})) :
    ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  (regularValue_iff_primitiveFiber hp hs b).mpr ⟨hm,h⟩

example [CompactSpace B] [ConnectedSpace B] (f : IsEllipticFibration E p)
    (h : IsDefiningSection (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b})) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas b h

end VerticalPeriodTests

section TimeCoordinateTests

open Filter Function Metric
open scoped Topology

example (a b : ℂ) :
    HasDerivAt (fun w ↦ discPrimitive a (fun z : ℂ × ℂ ↦ z.1 * z.2) (w,b)) (a * b) a :=
  (eventually_discPrimitive (p := (a,b)) (f := fun z ↦ z.1 * z.2)
    (Eventually.of_forall fun _ ↦ contDiffAt_fst.mul contDiffAt_snd)).self_of_nhds.2

example (z : ℂ × ℂ) (hz : z.2 ≠ 0) :
    ∃ G : ℂ × ℂ → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ G z ∧
      (∀ w, (G w).2 = w.2) ∧ ∀ᶠ w in 𝓝 z, fderiv ℂ G w (w.2,0) = (1,0) :=
  exists_product_time_coordinate (f := Prod.snd) (Eventually.of_forall fun _ ↦ contDiffAt_snd) hz

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  {V : X → E} {p : X → B} {x : X} {γ η : ℂ → X}

example (h : IsHolomorphicTrajectory V γ) (a : ℂ) :
    IsHolomorphicTrajectory V (fun z ↦ γ (z + a)) :=
  isHolomorphicTrajectory_iff_forall.mpr fun z ↦
    (isHolomorphicTrajectory_iff_forall.mp h (z + a)).translate

example [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ B] [FiniteDimensional ℂ E]
    (e : E ≃ₗ[ℂ] ℂ × ℂ) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (hn : V x ≠ 0)
    (hv : ∀ y, IsHolomorphicVectorFieldAt V y)
    (ht : ∀ y, modelDifferential E ℂ p y (V y) = 0) :
    HasFiberTimeCoordinate ℂ p V x :=
  exists_fiber_time_coordinate e hp hd (Eventually.of_forall hv) hn (Eventually.of_forall ht)

example (h : HasFiberTimeCoordinate ℂ p V x) (hp : Continuous p) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X,
      ∀ t ∈ ball (0 : ℂ) r, p (F t x) = p x ∧ IsTrajectoryAt V (fun z ↦ F z x) t := by
  obtain ⟨r,hr,F,hF⟩ := h.exists_flow_disc hp
  exact ⟨r,hr,F,fun t ht ↦ ⟨(hF.self_of_nhds t ht).projection,(hF.self_of_nhds t ht).trajectory⟩⟩

example [T2Space X] (h : IsHolomorphicTrajectory V γ) (k : IsHolomorphicTrajectory V η)
    (he : γ 0 = η 0) (hv : ∀ t, HasFiberTimeCoordinate ℂ p V (γ t)) : γ = η :=
  funext fun z ↦ eqOn_trajectory_of_time_coordinates isOpen_univ isPreconnected_univ
    (fun t _ ↦ isHolomorphicTrajectory_iff_forall.mp h t)
    (fun t _ ↦ isHolomorphicTrajectory_iff_forall.mp k t)
    (fun t _ ↦ hv t) (mem_univ 0) he (mem_univ z)

example [T2Space X] (hp : IsProperMap p) (b : B)
    (h : ∀ x, HasFiberTimeCoordinate ℂ p V x) :
    ∃ r : ℝ, 0 < r ∧ ∃ F : ℂ → X → X,
      ∀ x, p x = b → ∀ t ∈ ball (0 : ℂ) r, IsFiberFlowAt p V F t x := by
  obtain ⟨W,_,hb,_,r,hr,F,hF⟩ :=
    exists_common_fiber_flow hp isOpen_univ (fun x _ ↦ h x) (mem_univ b)
  exact ⟨r,hr,F,fun x hx ↦ hF x (hx ▸ hb)⟩

end TimeCoordinateTests

section EntireFiberFlowTests

open Function LineCocycle Filter
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {p : X → B} {V : X → E}
  {F G : ℂ → X → X} {S : Set B} {b : B}

example (h : IsEntireFiberFlow p V S F) {x : X} (hx : p x ∈ S) (a t : ℂ) :
    F (a - t) (F t x) = F a x := by rw [h.add x hx,sub_add_cancel]

example (h : IsEntireFiberFlow p V S F) (hb : b ∈ S) (x : ↥(p ⁻¹' {b})) (t : ℂ) :
    h.orbit hb (h.orbit hb x t) (-t) = x := by rw [h.orbit_add,neg_add_cancel,h.orbit_zero]

example (h : IsEntireFiberFlow p V S F) (hb : b ∈ S)
    (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ y, p y = b → V y ≠ 0)
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b) {s t : ℂ} :
    s - t ∈ timePeriods p F b ↔ F s x = F t x := by
  rw [h.timePeriods_eq hb A hn hc hx]
  exact h.sub_mem_periods_iff (hx ▸ hb)

example (h : IsEntireFiberFlow p V S F) (hb : b ∈ S)
    (A : EmbeddedAtlas ℂ E (p ⁻¹' {b})) (hn : ∀ y, p y = b → V y ≠ 0)
    (hc : IsPreconnected (p ⁻¹' {b})) {x : X} (hx : p x = b)
    [CompactSpace ↥(p ⁻¹' {b})] :
    Submodule.span ℝ (timePeriods p F b : Set ℂ) = ⊤ := by
  obtain ⟨_,hl⟩ := h.timePeriods_lattice hb A hn hc hx
  exact hl.span_top

example {t : ℂ}
    (ht : t ∈ timePeriods p F b) (x : X) (hx : p x = b) (s : ℂ) :
    F (s + t) x = F s x := (mem_timePeriods.mp ht x hx) s

variable [T2Space X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i j : κ} (hi : b ∈ verticalFlowDomain hp R e i)

include hi in
example (hc : IsPreconnected (p ⁻¹' {b})) :
    ∃ H, IsEntireFiberFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) H ∧
      ∃ _ : DiscreteTopology (timePeriods p H b), IsZLattice ℝ (timePeriods p H b) := by
  obtain ⟨H,hH⟩ := exists_vertical_flow hp hs R U hU e i
  exact ⟨H,hH,vertical_flow_lattice hp hs R U hU e hH hi hc⟩

variable (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hG : IsEntireFiberFlow p (verticalField hp hs R U hU e j) (verticalFlowDomain hp R e j) G)

include hi hF hG in
example (hj : b ∈ verticalFlowDomain hp R e j) (t : ℂ) (ht : t ∈ timePeriods p F b) :
    R.factor i j b * t ∈ timePeriods p G b :=
  (vertical_timePeriods_change hp hs R U hU e hF hG hi hj t).mpr ht

include hF in
example (hb : b ∈ R.domain i) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ c in 𝓝 b, c ∈ verticalFlowDomain hp R e i →
      ∀ t ∈ timePeriods p F c, ‖t‖ < δ → t = 0 := by
  obtain ⟨δ,hδ,h⟩ := exists_timePeriods_bound hp hs R U hU e hF hb
  exact ⟨δ,hδ,h.mono fun _ hc h' t ht hn ↦ Classical.byContradiction fun he ↦ hn.not_ge (hc h' t ht he)⟩

end EntireFiberFlowTests

section LocalPeriodTests

open Function Filter Metric LineCocycle
open scoped Topology

example (Λ : Submodule ℤ ℂ) [DiscreteTopology Λ] [IsZLattice ℝ Λ] :
    ∃ u v : ℂ, LinearIndependent ℝ ![u,v] ∧ Submodule.span ℤ {u,v} = Λ := by
  obtain ⟨P,hP⟩ := exists_periodPair Λ
  exact ⟨_,_,P.indep,hP⟩

example (P : PeriodPair) :
    periodMap P.ω₁ P.ω₂ (1 / 2,0) ∉ P.lattice := by
  intro h
  have hm := period_eq_zero_of_small_coordinates (P := P)
    (z := (1 / 2,0)) (by norm_num [Prod.norm_def]) h
  have he := injective_periodMap P.indep (hm.trans (map_zero _).symm)
  norm_num at he

example (P : PeriodPair) {L : Submodule ℤ ℂ} (h : P.lattice ≤ L) (hn : L ≠ P.lattice) :
    ∃ z ∈ closedBall (0 : ℝ × ℝ) (1 / 2),
      periodMap P.ω₁ P.ω₂ z ∈ L ∧ periodMap P.ω₁ P.ω₂ z ≠ 0 := by
  by_contra! h'
  exact hn (eq_lattice_of_small_periods P (h P.ω₁_mem_lattice) (h P.ω₂_mem_lattice) h')

example {L : ℂ → Submodule ℤ ℂ} {u v : ℂ → ℂ} (P : PeriodPair)
    (hu : ContinuousAt u 0) (hv : ContinuousAt v 0) (h₁ : u 0 = P.ω₁) (h₂ : v 0 = P.ω₂)
    (hL : L 0 = P.lattice) (ha : ∀ c, u c ∈ L c) (hb : ∀ c, v c ∈ L c)
    (hs : ∀ t : ℂ, (t ∈ L 0 → t = 0) →
      ∀ᶠ z in 𝓝 (t,(0 : ℂ)), z.1 ∈ L z.2 → z.1 = 0) :
    ∀ᶠ c in 𝓝 (0 : ℂ), L c = Submodule.span ℤ {u c,v c} :=
  (eventually_periodPair hu hv (by rw [h₁,h₂]; exact P.indep)
    (by rw [h₁,h₂]; exact hL) (Eventually.of_forall ha) (Eventually.of_forall hb) hs).mono
      fun _ h ↦ h.2

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i : κ} {F : ℂ → X → X}
  (hF : IsEntireFiberFlow p (verticalField hp hs R U hU e i) (verticalFlowDomain hp R e i) F)
  (hc : ∀ c, IsConnected (p ⁻¹' {c})) {b : B} (hb : b ∈ verticalFlowDomain hp R e i)

include hF hc hb

example (t : ℂ) (ht : t ∈ timePeriods p F b) :
    ∃ g : B → ℂ, g b = t ∧ ContinuousAt g b ∧
      ∀ᶠ c in 𝓝 b, g c ∈ timePeriods p F c := by
  obtain ⟨g,hg,hm,_⟩ := vertical_period_graph hp hs R U hU e hF hc hb ht
  exact ⟨g,hg,hm.self_of_nhds.1.continuousAt,hm.mono fun _ h ↦ h.2⟩

example [T2Space X] :
    ∃ u v : B → ℂ, ∀ᶠ c in 𝓝 b,
      ∀ t ∈ timePeriods p F c, ∃ m n : ℤ, m * u c + n * v c = t := by
  obtain ⟨u,v,h⟩ := vertical_periodPair hp hs R U hU e hF hc hb
  refine ⟨u,v,h.mono ?_⟩
  rintro c ⟨_,_,hi,he⟩ t ht
  rw [he] at ht
  exact PeriodPair.mem_lattice (L := ⟨u c,v c,hi⟩) |>.mp ht

end LocalPeriodTests

section PeriodSumsTests

open Function Filter
open scoped Topology

example {L M : Submodule ℤ ℂ} {a : ℂ} (ha : a ≠ 0) (h : ∀ z, a * z ∈ M ↔ z ∈ L) :
    latticeSum M 6 * a ^ 6 = latticeSum L 6 := by
  rw [latticeSum_scale ha h]
  field_simp

example {z w : ℂ} (h : 1 ≤ ‖z - w‖) : squarePeriodIndex 2 z ≠ squarePeriodIndex 2 w := by
  intro he
  linarith [norm_lt_of_squarePeriodIndex_eq (by norm_num) he]

example : ∃ C : ℝ, ∀ L : Submodule ℤ ℂ,
    (∀ t ∈ L, t ≠ 0 → 1 ≤ ‖t‖) → ‖latticeSum L 4‖ ≤ C := by
  obtain ⟨C,-,h⟩ := exists_latticeSum_bound (δ := 1) (by norm_num) (k := 4) (by decide)
  exact ⟨C,h⟩

example {u v : ℂ → ℂ} (h : ∀ᶠ z in 𝓝 (0 : ℂ), DifferentiableAt ℂ u z ∧
    DifferentiableAt ℂ v z ∧ LinearIndependent ℝ ![u z,v z]) :
    DifferentiableAt ℂ (fun z ↦ latticeSum (Submodule.span ℤ {u z,v z}) 6) 0 :=
  (analyticAt_latticeSum (k := 6) (L := fun z ↦ Submodule.span ℤ {u z,v z}) (by decide)
    (h.mono fun _ hz ↦ ⟨hz.1,hz.2.1,hz.2.2,rfl⟩)).differentiableAt

example (P : PeriodPair) (a : ℂ) :
    periodDiscriminant (a ^ (-4 : ℤ) * latticeSum P.lattice 4)
        (a ^ (-6 : ℤ) * latticeSum P.lattice 6) =
      a ^ (-12 : ℤ) * (P.g₂ ^ 3 - 27 * P.g₃ ^ 2) := by
  rw [periodDiscriminant_scale,periodDiscriminant_eq]

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  [T2Space X] {F : κ → ℂ → X → X}
  (hF : ∀ i, IsEntireFiberFlow p (verticalField hp hs R U hU e i)
    (verticalFlowDomain hp R e i) (F i))
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

include hF hc

example (s t : (R.power (-4)).sections)
    (hs₄ : ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
      (R.power (-4)).coeff s.val i b = latticeSum (timePeriods p (F i) b) 4)
    (ht₄ : ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
      (R.power (-4)).coeff t.val i b = latticeSum (timePeriods p (F i) b) 4) :
    s = t :=
  (existsUnique_periodSumSection hp hs R U hU e hF hc (k := 4) (by decide)).unique hs₄ ht₄

example : ∃ d : (R.power (-12)).sections, ∀ i, ∀ b ∈ verticalFlowDomain hp R e i,
    ∀ P : PeriodPair, timePeriods p (F i) b = P.lattice →
      (R.power (-12)).coeff d.val i b = P.g₂ ^ 3 - 27 * P.g₃ ^ 2 := by
  obtain ⟨s,t,h⟩ := exists_vertical_discriminant hp hs R U hU e hF hc
  exact ⟨R.periodDiscriminantSection s t,fun i b hb ↦ (h i b hb).2.2⟩

end PeriodSumsTests

section EllipticEulerBoundTests

open Function Filter
open scoped Topology

example (P : PeriodPair) : ∃ z ∉ P.lattice, P.weierstrassP z = 0 :=
  exists_weierstrassP_eq P 0

example (P : PeriodPair) (h : P.g₂ = 0) : P.g₃ ≠ 0 := by
  intro hz
  exact discriminant_ne_zero_of_periodPair P (by simp [h,hz])

example (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L]
    (h : latticeSum L 6 = 0) : latticeSum L 4 ≠ 0 := by
  intro hz
  exact periodDiscriminant_ne_zero L (by simp [periodDiscriminant,h,hz])

example {P Q : PeriodPair} (h : P.weierstrassP =ᶠ[𝓝[≠] 0] Q.weierstrassP) :
    Q.ω₂ ∈ P.lattice := by
  rw [lattice_eq_of_weierstrassP_germ h]
  exact Q.ω₂_mem_lattice

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)

include f hm

example : 0 ≤ structureEulerChar E X := f.structureEulerChar_nonneg hm

example (h : 0 < structureEulerChar E X) :
    ∃ x, ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  by_contra! hd
  exact h.ne' (f.structureEulerChar_eq_zero_of_submersion hm hd)

example [CompactSpace B] : ∃ A : Function.locallyFinsupp B ℤ,
    0 ≤ A ∧ CurveDivisor.degree A = 12 * structureEulerChar E X := by
  obtain ⟨A,hA,-,he⟩ := f.exists_discriminantDivisor hm
  exact ⟨A,hA,he⟩

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
    (h : structureEulerChar E X = 0) :
    ∃ D : f.PeriodData, (D.R.power (-12)).IsTrivial := by
  obtain ⟨D⟩ := f.nonempty_periodData hm
  exact ⟨D,D.discriminant,D.euler_eq_zero_iff.mp h⟩

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B] :
    ∃ D : f.PeriodData, ∀ b, D.discriminant.val b = 0 →
      ∃ x, p x = b ∧ ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  obtain ⟨D⟩ := f.nonempty_periodData hm
  refine ⟨D,fun b hb ↦ ?_⟩
  obtain ⟨x,hx,hp⟩ := D.support_discriminantDivisor_subset
    (show b ∈ Function.support D.discriminantDivisor by rw [D.support_discriminantDivisor]; exact hb)
  exact ⟨x,hp,hx⟩

end EllipticEulerBoundTests

section SmoothFiberEqualityTests

open Filter Function
open scoped Topology

example {P Q : PeriodPair} (h₂ : P.g₂ = Q.g₂) (h₃ : P.g₃ = Q.g₃) :
    P.ω₁ ∈ Q.lattice := by
  rw [← lattice_eq_of_invariants h₂ h₃]
  exact P.ω₁_mem_lattice

example {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]
    (h₄ : latticeSum L 4 = latticeSum M 4) (h₆ : latticeSum L 6 = latticeSum M 6) : M = L :=
  (lattice_eq_of_latticeSum h₄ h₆).symm

example {L M : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L]
  [DiscreteTopology M] [IsZLattice ℝ M]
    {a : ℂ} (ha : a ≠ 0)
    (h₄ : a ^ 4 * latticeSum M 4 = latticeSum L 4)
    (h₆ : a ^ 6 * latticeSum M 6 = latticeSum L 6)
    {t : ℂ} (ht : t ∈ L) : a * t ∈ M :=
  (mem_scaled_lattice_of_latticeSum ha h₄ h₆ t).mpr ht

example {v : ℂ → ℂ} (hv : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ v z ∧ v z ≠ 0) :
    ∃ a : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), a z ^ 6 * v z = 1 := by
  obtain ⟨a,ha⟩ := exists_local_period_scale (b := (0 : ℂ)) (u := fun _ ↦ 0)
    (v := v) (x := 0) (y := 1) (Or.inr one_ne_zero)
    (Eventually.of_forall fun z ↦ ⟨contMDiffAt_const,(hv z).1,Or.inr (hv z).2,by simp⟩)
  exact ⟨a,ha.mono fun _ h ↦ h.2.2.2⟩

example {u : ℂ → ℂ} (hu : ∀ z, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ u z ∧ u z ≠ 0) :
    ∃ a : ℂ → ℂ, ∀ᶠ z in 𝓝 (0 : ℂ), a z ^ 4 * u z = 1 := by
  obtain ⟨a,ha⟩ := exists_local_period_scale (b := (0 : ℂ)) (v := fun _ ↦ 0)
    (u := u) (y := 0) (x := 1) (Or.inl one_ne_zero)
    (Eventually.of_forall fun z ↦ ⟨(hu z).1,contMDiffAt_const,Or.inl (hu z).2,by simp⟩)
  exact ⟨a,ha.mono fun _ h ↦ h.2.2.1⟩

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hχ : structureEulerChar E X = 0)

include f hm hχ

example (b : B) : IsSmoothHypersurface ℂ E (p ⁻¹' {b}) :=
  f.isSmoothHypersurface_of_euler_eq_zero hm hχ b

example (b : B) : ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas_of_euler_eq_zero hm hχ b

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example (b : B) (x : X) (hx : p x = b) :
    Surjective (sectionDifferential (primitiveFiberSection f.holomorphic f.surjective b) x) :=
  (f.isDefiningSection_of_euler_eq_zero hm hχ b).transverse x
    ((primitiveFiberSection_zero_iff _ _ b x).mpr hx)

example (b : B) (hb : fiberMultiplicity f.holomorphic f.surjective b ≠ 1)
    (x : X) (hx : p x = b) : ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  rw [f.regularPoint_iff_multiplicity_one_of_euler_eq_zero hm hχ x,hx]
  exact hb

example (h : ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1) :
    ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  f.submersion_of_euler_eq_zero hm hχ h

end SmoothFiberEqualityTests

section EulerSmoothSupportTests

open Function LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]

example {g : M → ℂ} (A : RootPresentation E g) {r s : A.Cover}
    (h : A.parameter r = A.parameter s) (hs : A.parameter s ≠ 0)
    (he : A.projection r = A.projection s) : r = s :=
  A.injOn_projection_fiber hs h rfl he

example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
    {g : M → ℂ} (A : RootPresentation E g) (ha : A.IsReduced) {r : A.Cover}
    (hr : hypersurfaceRegularLocus E (g ⁻¹' {0}) = g ⁻¹' {0}) (hz : A.parameter r = 0) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) A.parameter r) :=
  A.surjective_parameter_of_regularLocus ha (hr.symm ▸ (A.parameter_eq_zero_iff r).mp hz)

end EulerSmoothSupportTests

section EllipticEulerTests

open Function LineCocycle

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    structureEulerChar E X = 0 :=
  (f.euler_eq_zero_iff_smooth_supports hm).mpr hs

example (b : B) (hb : ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    0 < structureEulerChar E X :=
  (f.euler_pos_iff_singular_support hm).mpr ⟨b,hb⟩

example (hχ : 0 < structureEulerChar E X) :
    ∃ b, hypersurfaceRegularLocus E (p ⁻¹' {b}) ≠ p ⁻¹' {b} := by
  exact not_forall.mp (mt (f.euler_eq_zero_iff_regularLocus hm).mpr hχ.ne')

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) (b : B) :
    ∃ a : EmbeddedAtlas ℂ E (p ⁻¹' {b}), a.genus = 1 :=
  f.exists_genus_one_atlas_of_euler_eq_zero hm ((f.euler_eq_zero_iff_smooth_supports hm).mpr hs) b

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

omit hm in
example (D : f.PeriodData) (b : B) (hb : D.discriminant.val b = 0) :
    hypersurfaceRegularLocus E (p ⁻¹' {b}) ≠ p ⁻¹' {b} :=
  fun h ↦ D.discriminant_ne_zero_of_regularLocus b h hb

example (hs : ∀ b, IsDefiningSection
    (primitiveFiberSection f.holomorphic f.surjective b) (p ⁻¹' {b})) :
    structureEulerChar E X = 0 :=
  (f.euler_eq_zero_iff_primitiveFiber hm).mpr hs

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) (x : X) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) ↔ fiberMultiplicity f.holomorphic f.surjective (p x) = 1 :=
  f.regularPoint_iff_multiplicity_one_of_euler_eq_zero hm
    ((f.euler_eq_zero_iff_smooth_supports hm).mpr hs) x

end EllipticEulerTests

section EllipticProductTests

open Function LineCocycle

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

include f hm

example (h : structureEulerChar E X = 0) (b : B)
    (hb : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      ∃ Z : Set B, IsOpen Z ∧ b ∈ Z ∧
        ∃ e : PartialDiffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) X
          (B × AddAction.orbitRel.Quotient L ℂ) ∞,
          e.source = p ⁻¹' Z ∧ e.target = Z ×ˢ univ ∧ ∀ x ∈ e.source, (e x).1 = p x := by
  obtain ⟨L,hd,hl,hc⟩ := f.exists_regular_productCharts hm h
  exact ⟨L,hd,hl,hc b hb⟩

example (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    structureEulerChar E X = 0 :=
  f.euler_eq_zero_of_submersion hm hd

example (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] (q : B ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ C) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) (q ∘ p) :=
  f.exists_ellipticBundle_comp_of_submersion hm q.isLocalDiffeomorph q.injective q.surjective hd

example {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F]
    (h : IsHolomorphicFiberBundle E ℂ ℂ F p) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  (f.submersion_iff_ellipticBundle hm).mp h.surjective_mfderiv

variable [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example (h : structureEulerChar E X = 0)
    (hn : ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1) :
    ∃ (L : Submodule ℤ ℂ) (_ : DiscreteTopology L), IsZLattice ℝ L ∧
      IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  f.exists_ellipticBundle_of_euler_eq_zero hm h hn

example {F : Type} [TopologicalSpace F] [ChartedSpace ℂ F]
    (h : IsHolomorphicFiberBundle E ℂ ℂ F p) :
    ∀ b, fiberMultiplicity f.holomorphic f.surjective b = 1 :=
  ((f.submersion_iff_euler_eq_zero hm).mp h.surjective_mfderiv).2

example (b : B) (hb : fiberMultiplicity f.holomorphic f.surjective b ≠ 1)
    {L : Submodule ℤ ℂ} [DiscreteTopology L] [IsZLattice ℝ L] :
    ¬ IsHolomorphicFiberBundle E ℂ ℂ (AddAction.orbitRel.Quotient L ℂ) p :=
  fun h ↦ hb (((f.ellipticBundle_iff_euler_eq_zero hm).mp
    ⟨L,inferInstance,inferInstance,h⟩).2 b)

end EllipticProductTests

section CurveLatticeTests

open Function

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example (hg : curveGenus B = 1) : IsComplexTorus ℂ B :=
  isComplexTorus_iff_curveGenus_eq_one.mpr hg

example (hg : curveGenus B = 1) (b : B) :
    ∃ γ : ℂ → B, γ 0 = b ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ γ ∧ Surjective γ := by
  obtain ⟨L,hL,hl,e,he⟩ := exists_curve_quotient_of_genus_one hg b
  exact ⟨e ∘ translationProjection L,he,
    fun x ↦ (isLocalDiffeomorph_translationProjection L x).comp _ _ (e.isLocalDiffeomorph _),
    e.surjective.comp Quotient.mk_surjective⟩

example (s : (canonicalLine ℂ B).sections) (hs : ∀ b, s.val b ≠ 0) (b : B) :
    ∃ γ : ℂ → B, γ 0 = b ∧ modelDifferential ℂ ℂ γ 0 1 = (s.val b)⁻¹ := by
  obtain ⟨L,hL,hl,e,he,h⟩ := exists_curve_quotient_of_frame s hs b
  refine ⟨e ∘ translationProjection L,he,?_⟩
  rw [h.velocity,comp_apply,he]

end CurveLatticeTests

section BiellipticDimensionTests

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [ConnectedSpace X]

example (h : IsBiellipticSurface E X) : algebraicDimension E X ≠ 1 :=
  h.one_lt_algebraicDimension.ne'

variable [T2Space X]

example (d : Module.finrank ℂ E = 2) (h : HasEllipticBundle E X)
    (ha : algebraicDimension E X = 1) : canonicalOrder E X = 1 :=
  h.canonicalOrder_of_algebraicDimension_le_one d ha.le

end BiellipticDimensionTests

section PositiveGenusCasesTests

open Function

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p) (hg : 0 < curveGenus B)
  (ha : algebraicDimension E X ≤ 1)

include f hm hg

example (hk : kodairaDimension E X = 0) (x : X) :
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) :=
  ((f.kodaira_eq_zero_iff_genus_one_submersion hm hg).mp hk).2 x

example (hk : kodairaDimension E X ≠ 1) : HasEllipticBundle E X :=
  f.hasEllipticBundle_of_ne_one hm hg hk

include ha

example (hk : kodairaDimension E X ≠ 1) :
    IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X :=
  f.primary_or_torus_of_pos_genus hm hg ha hk

example (hk : kodairaDimension E X ≠ 1) :
    firstBettiNumber X = 3 ∨ firstBettiNumber X = 4 := by
  rcases (f.classification_of_pos_genus hm hg ha).resolve_left hk with
    ⟨_,_,_,_,⟨_,h⟩|⟨_,h⟩⟩
  · exact Or.inl h
  · exact Or.inr h

end PositiveGenusCasesTests

section EllipticGenusZeroNumberTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

example (hk : kodairaDimension E X = 1) : IsProperlyEllipticSurface E X :=
  f.properlyElliptic_iff.mpr hk

variable (hb : curveGenus B = 0)

include hb

example (hχ : structureEulerChar E X = 0) :
    finrank ℂ (holomorphicCohomology E X 1) = 1 := by
  rw [(f.finrank_cohomology_of_genus_zero hb).1,hχ]
  decide

example (hχ : structureEulerChar E X = 1) :
    Subsingleton (holomorphicCohomology E X 1) ∧
      Subsingleton (holomorphicCohomology E X 2) :=
  ⟨(f.subsingleton_first_iff_of_genus_zero hb).mpr hχ.ge,
    (f.subsingleton_second_iff_of_genus_zero hb).mpr hχ.le⟩

example (hχ : structureEulerChar E X = 2) : plurigenus E X 1 = 1 := by
  rw [f.plurigenus_one_of_genus_zero hb,hχ]
  decide

variable (hm : IsRelativelyMinimal E p)

include hm

example (hχ : 2 ≤ structureEulerChar E X) (hk : kodairaDimension E X ≠ 1) :
    (canonicalLine E X).IsTrivial ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 :=
  ((isK3Surface_iff E X).mp (f.k3_of_two_le_of_ne_one hm hb hχ hk).1).2

example [Nontrivial B] (h : IsK3Surface E X) :
    multipleFiberList f.holomorphic f.surjective = [] :=
  ((f.k3_iff_of_genus_zero hm hb).mp h).2

example (hχ : structureEulerChar E X = 0) (hk : kodairaDimension E X = 0) :
    canonicalOrder E X ∣ 12 := by
  rcases f.canonicalOrder_of_euler_zero_of_kodaira_zero hm hb hχ hk with h|h|h|h <;>
    rw [h] <;> decide

end EllipticGenusZeroNumberTests

section HolomorphicChernLiftingTests

open ANNS.AlgebraicTopology Function

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]

example (a : SingularCohomology M ℤ 2) (ha : singularToHolomorphic E M (Int.castAddHom ℂ) 2 a = 0) :
    ∃ L : LineCocycle E M M, L.firstChern = a :=
  LineCocycle.exists_firstChern_of_singularToHolomorphic_eq_zero E M a ha

example (h : Subsingleton (holomorphicCohomology E M 2)) (a : Singular.IntegralCohomology M 2) :
    ∃ L : LineCocycle E M M, L.firstChernLift = a :=
  LineCocycle.surjective_firstChernLift E M h a

example (h₁ : Subsingleton (holomorphicCohomology E M 1))
    (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (a : Multiplicative (SingularCohomology M ℤ 2)) :
    ∃! b : PicardGroup E M, PicardGroup.firstChern E M b = a := by
  obtain ⟨hi,hs⟩ := PicardGroup.bijective_firstChern E M h₁ h₂
  obtain ⟨b,hb⟩ := hs a
  exact ⟨b,hb,fun c hc ↦ hi (hc.trans hb.symm)⟩

end HolomorphicChernLiftingTests

section NumericalChernTests

open ANNS.AlgebraicTopology Singular

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  (d : finrank ℂ E = 2)
  [ConnectedSpace X] (L : LineCocycle E X X)

example (h₂ : Subsingleton (holomorphicCohomology E X 2)) :
    (∀ K : LineCocycle E X X, L.intersectionNumber d K = 0) ↔
      ∃ n : ℕ, 0 < n ∧ n • L.firstChern = 0 := by
  refine ⟨L.exists_nsmul_firstChern_eq_zero_of_intersection_zero d h₂,?_⟩
  rintro ⟨n,hn,h⟩ K
  exact L.intersection_zero_of_nsmul_firstChern_eq_zero d hn h K

example (K : LineCocycle E X X) :
    L.intersectionNumber d K =
      surfacePairing X d (surfaceIntegralDuality X d L.firstChern)
        (surfaceIntegralDuality X d K.firstChern) :=
  L.intersectionNumber_eq_surfacePairing d K

end NumericalChernTests

section AlgebraicEulerCasesTests

open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)

include f hb ha

example (h : structureEulerChar E X = 0) (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • ((CurveDivisor.line (CurveDivisor.point b)).pullback
      f.holomorphic).firstChern = 0 :=
  f.exists_fiber_exponent_of_genus_zero hb ha h b

example (h : 0 < structureEulerChar E X) : 2 ≤ structureEulerChar E X := by
  have := f.euler_ne_one_of_genus_zero hb ha
  omega

example (hm : IsRelativelyMinimal E p) (hk : kodairaDimension E X ≠ 1)
    (h : structureEulerChar E X ≠ 0) : IsK3Surface E X :=
  ((f.genus_zero_euler_cases hb ha hm).resolve_left (fun h' ↦ hk h'.2)).resolve_right h

end AlgebraicEulerCasesTests

section EllipticSphereBettiTests

open Function

open Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (hb : curveGenus B = 0)
  (ha : algebraicDimension E X ≤ 1)
  (hχ : structureEulerChar E X = 0)

include f hb ha hχ

example [Nontrivial B] (b : B) :
    ∃ n : ℕ, 0 < n ∧ n • (primitiveFiberLine f.holomorphic f.surjective b).firstChern = 0 :=
  f.exists_primitiveFiber_exponent_of_genus_zero hb ha hχ b

example (hm : IsRelativelyMinimal E p) (S : Set B) (hs : S.Finite) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = firstBettiNumber X + (Nat.card S : ℕ∞) :=
  f.firstBettiNumber_delete_fibers hb ha hχ hm hs

example (hm : IsRelativelyMinimal E p) : firstBettiNumber X = 1 :=
  f.firstBettiNumber_of_genus_zero_euler_zero hb ha hχ hm

omit hχ in
example (hm : IsRelativelyMinimal E p) (hk : ¬ IsK3Surface E X)
    (hv : ¬ IsClassVII E X) (he : kodairaDimension E X ≠ 1) :
    firstBettiNumber X = 1 ∧ canonicalOrder E X ≠ 1 := by
  rcases f.alternatives_of_genus_zero hb ha hm with h|h|h|⟨h,_,_,hc⟩
  · exact (he h.2).elim
  · exact (hk h).elim
  · exact (hv h).elim
  exact ⟨h,by omega⟩

end EllipticSphereBettiTests

section EllipticSphereInvariantTests

open Function TopologicalSpace

open DirectImage
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  {p : X → RiemannSphere} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1) (hχ : structureEulerChar E X = 0)

include f ha hχ

example {U : Opens RiemannSphere}
    (hd : ∀ x, p x ∈ U → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) (a : U) :
    Module.finrank ℚ (invariantFiberClasses
      (⟨p,f.holomorphic.continuous⟩ : C(X,RiemannSphere)) a 1) = 2 :=
  f.finrank_invariantFiberClasses_of_euler_zero ha hχ hd a

example {S : Set RiemannSphere} (hs : S.Finite) (hn : S.Nonempty)
    (hd : ∀ x, p x ∉ S → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hx : firstBettiNumber ↥(p ⁻¹' Sᶜ) ≠ ⊤) :
    firstBettiNumber ↥(p ⁻¹' Sᶜ) = ((Nat.card S - 1 + 2 : ℕ) : ℕ∞) :=
  f.firstBettiNumber_punctured_sphere_tube ha hχ hs hn hd hx

end EllipticSphereInvariantTests

section TorsionSurfaceMapTests

open Function
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (d : finrank ℂ E = 2) (ho : 0 < canonicalOrder E X)

include hp d

include ho in
example (hc : ∀ b, IsConnected (p ⁻¹' {b})) : IsEllipticFibration E p :=
  isEllipticFibration_of_canonicalOrder_pos hp d ho hc

include ho in
example (hs : Surjective p) : IsEllipticSurface E X :=
  isEllipticSurface_of_canonicalOrder_pos hp d ho hs

example (hs : Surjective p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ 0 < canonicalOrder E X :=
  isSecondaryKodairaSurface_iff_of_curve_map hp d hs

end TorsionSurfaceMapTests

section EllipticOrderRecognitionTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)

include f

example (ho : canonicalOrder E X = 1) (hb : curveGenus B = 0) : IsK3Surface E X :=
  ((f.cases_of_canonicalOrder_one ho).resolve_right (fun h ↦ by have := h.1; omega)).2

example (hm : IsRelativelyMinimal E p) :
    IsSecondaryKodairaSurface E X ↔ firstBettiNumber X = 1 ∧ kodairaDimension E X = 0 :=
  f.secondary_iff hm

end EllipticOrderRecognitionTests

section AlgebraicSurfaceRecognitionTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 1)

include hm ha

example : IsProperlyEllipticSurface E X ∨ IsClassVII E X ∨ IsK3Surface E X ∨
    IsSecondaryKodairaSurface E X ∨ IsPrimaryKodairaSurface E X ∨ IsComplexTorus E X := by
  rcases hm.classification_of_algebraicDimension_one ha with h|h|⟨_,h|h|h|h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h.1))
  · exact .inr (.inr (.inr (.inl h.1)))
  · exact .inr (.inr (.inr (.inr (.inl h.1))))
  · exact .inr (.inr (.inr (.inr (.inr h.1))))

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 0) : IsK3Surface E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.1.mpr ⟨hk,hb⟩

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 1) :
    canonicalOrder E X = 2 ∨ canonicalOrder E X = 3 ∨
      canonicalOrder E X = 4 ∨ canonicalOrder E X = 6 :=
  ((hm.recognition_of_algebraicDimension_one ha).2.2.2.1.mpr ⟨hk,hb⟩).canonicalOrder_cases

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 3) :
    IsPrimaryKodairaSurface E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.2.2.1.mpr ⟨hk,hb⟩

example (hk : kodairaDimension E X = 0) (hb : firstBettiNumber X = 4) :
    IsComplexTorus E X :=
  (hm.recognition_of_algebraicDimension_one ha).2.2.2.2.2.mpr ⟨hk,hb⟩

end AlgebraicSurfaceRecognitionTests

section MeromorphicPullbackTests

open Filter Function LineCocycle MeromorphicFunction
open scoped Topology

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  [ConnectedSpace X] (hs : Surjective p)

example [ConnectedSpace Y] : Injective (meromorphicFunctions.pullback hp hs) :=
  meromorphicFunctions.pullback_injective hp hs

example (c : ℂ) : meromorphicFunctions.pullback hp hs
    (algebraMap ℂ (meromorphicFunctions F Y) c) = algebraMap ℂ (meromorphicFunctions E X) c :=
  (meromorphicFunctions.pullback hp hs).commutes c

example {f : meromorphicFunctions F Y} {a b : Y → ℂ} {x : X}
    (h : RepresentsAt F f.val a b (p x)) (hb : ¬ b ∘ p =ᶠ[𝓝 x] 0) :
    RepresentsAt E (meromorphicFunctions.pullback hp hs f).val (a ∘ p) (b ∘ p) x :=
  h.pullback hp hs hb

example {ι : Type} {L : LineCocycle F Y ι} (s t : L.sections)
    (ht : Dense {y | t.val y ≠ 0}) :
    meromorphicFunctions.pullback hp hs (meromorphicQuotient s t ht) =
      meromorphicQuotient (L.pullbackSections hp s) (L.pullbackSections hp t)
        (dense_nonzero_pullbackSections hp t ht hs) :=
  meromorphicFunctions.pullback_meromorphicQuotient hp hs s t ht

example [ConnectedSpace Y] {q : Y → Y} (hq : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,F) ∞ q)
    (ht : Surjective q) (f : meromorphicFunctions F Y) :
    meromorphicFunctions.pullback (hq.comp hp) (ht.comp hs) f =
      meromorphicFunctions.pullback hp hs (meromorphicFunctions.pullback hq ht f) :=
  meromorphicFunctions.pullback_comp hp hs hq ht f

include hp hs in
example [ConnectedSpace Y] (h : algebraicDimension E X ≤ 1) :
    algebraicDimension F Y ≤ 1 :=
  (algebraicDimension_le_of_surjective hp hs).trans h

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] {r : X → B}
    (hr : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ r) (ht : Surjective r) (h : algebraicDimension E X ≤ 1) :
    algebraicDimension E X = 1 :=
  h.antisymm (one_le_algebraicDimension_of_curve_map hr ht)

end MeromorphicPullbackTests

section EllipticDescentTests

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {π : X → Y}

include f ha

example (hπ : IsPointBlowdown E π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p :=
  f.existsUnique_descend_of_pointBlowdown ha hπ

example {n : ℕ} (hπ : IsBlowdownSequence E n π) :
    ∃! q : Y → B, IsEllipticFibration E q ∧ q ∘ π = p :=
  f.existsUnique_descend_of_blowdownSequence ha hπ

example (M : MinimalModel E X) :
    ∃ q : M.Space → B, ∃ g : IsEllipticFibration E q, IsRelativelyMinimal E q ∧
      (∀ b, M.projection ⁻¹' (q ⁻¹' {b}) = p ⁻¹' {b}) ∧
      ∀ u : meromorphicFunctions ℂ B, meromorphicFunctions.pullback f.holomorphic f.surjective u =
        meromorphicFunctions.pullback M.holomorphic M.surjective
          (meromorphicFunctions.pullback g.holomorphic g.surjective u) := by
  obtain ⟨q,⟨g,hm,he⟩,_⟩ := M.existsUnique_elliptic_descend (f.algebraicDimension_eq_one ha) f
  exact ⟨q,g,hm,fun b ↦ (M.compare_fiber he b).1,M.compare_elliptic_pullback f g he⟩

omit ha in
example (hm : IsRelativelyMinimal E p) : canonicalSquare X f.dimension = 0 :=
  f.canonicalSquare_eq_zero hm

end EllipticDescentTests

section AlgebraicModelTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 1)

include ha

example : algebraicDimension E M.Space = 1 :=
  M.algebraicDimension_eq_one ha

example (hm : IsMinimalSurface E X) :
    canonicalSquare X hm.dimension = 0 ∧ 0 ≤ structureEulerChar E X :=
  hm.numerical_bounds_of_algebraicDimension_one ha

example : canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  M.canonicalSquare_of_algebraicDimension_one ha

example (h : kodairaDimension E X = ⊥) : IsClassVII E M.Space :=
  (M.recognition_of_algebraicDimension_one ha).2.1.mpr h

example (h : kodairaDimension E X = 0) (hb : firstBettiNumber X = 1) :
    IsSecondaryKodairaSurface E M.Space :=
  (M.recognition_of_algebraicDimension_one ha).2.2.2.1.mpr ⟨h,hb⟩

example (d : finrank ℂ E = 2) :
    ∃ N : MinimalModel E X, algebraicDimension E N.Space = 1 ∧
      (IsProperlyEllipticSurface E N.Space ∨ IsClassVII E N.Space ∨
        IsK3Surface E N.Space ∨ IsSecondaryKodairaSurface E N.Space ∨
        IsPrimaryKodairaSurface E N.Space ∨ IsComplexTorus E N.Space) := by
  obtain ⟨⟨N⟩,_,_,_,_,_,_,_,_,_,_,h⟩ := classification_of_algebraicDimension_one d ha
  exact ⟨N,(h N).1,(h N).2.2⟩

end AlgebraicModelTests

section AlgebraicDimensionZeroTests

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0) {ι : Type*} (A : LineCocycle E X ι)

include ha

example (t : A.sections) (ht : t ≠ 0) (s : A.sections) : ∃ c : ℂ, c • t = s :=
  LineCocycle.exists_smul_of_algebraicDimension_zero ha ht s

example (m : ℤ) : finrank ℂ (canonicalPower E X m) ≤ 1 :=
  finrank_canonicalPower_le_one_of_algebraicDimension_zero ha m

example [CompactSpace X] [T2Space X] : kodairaDimension E X ≤ 0 :=
  kodairaDimension_le_zero_of_algebraicDimension_zero ha

example [CompactSpace X] {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
    [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : X → B}
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (x y : X) : p x = p y :=
  curveMap_eq_of_algebraicDimension_zero ha hp x y

example [T2Space X] (M : MinimalModel E X) : algebraicDimension E M.Space = 0 :=
  M.algebraicDimension_eq_zero ha

end AlgebraicDimensionZeroTests

section EffectiveSquareZeroTests

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)
    {ι : Type*} {A : LineCocycle E X ι} {s : A.sections} (hs : s ≠ 0)
    (hsq : A.intersectionNumber d A = 0) : (canonicalLine E X).intersectionNumber d A = 0 :=
  LineCocycle.intersectionNumber_eq_zero_of_algebraicDimension_zero d ha hs hsq.ge _

end EffectiveSquareZeroTests

section HolomorphicOneFormTests

open ComplexGeometry.holomorphicOneForms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {a b x : X} (α β : holomorphicOneForms E X)

example (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) (v : E) :
    chartCovector α.val a x v =
      chartCovector α.val b x (tangentCoordChange 𝓘(ℂ,E) a b x v) := by
  rw [chartCovector_change α.val ha hb]
  rfl

example (ha : x ∈ (chartAt E a).source) (v : E) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ chartCovector α.val a y v) x :=
  contMDiffAt_apply α ha v

example {f : X → ℂ} (h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) :
    (mvfderiv 𝓘(ℂ,E) f : X → E →L[ℂ] ℂ) ∈ holomorphicOneForms E X :=
  of_primitive h

variable (e : Basis (Fin 2) ℂ E)

example : planeWedge e (e.coord 1) (e.coord 0) = -1 := by
  rw [planeWedge_swap,planeWedge_coord]

example : let T := e.constr ℂ ![(2 : ℂ) • e 1,(3 : ℂ) • e 0]
    planeWedge e ((e.coord 0).comp T) ((e.coord 1).comp T) = -6 ∧
      LinearMap.det T = -6 := by
  intro T
  have h : planeWedge e ((e.coord 0).comp T) ((e.coord 1).comp T) = -6 := by
    norm_num [planeWedge,T,Basis.coord_apply]
  exact ⟨h,by simpa only [planeWedge_comp, planeWedge_coord, mul_one] using h⟩

variable [FiniteDimensional ℂ E] [ConnectedSpace X]

example : wedge e β α = -wedge e α β := wedge_swap e α β

example (ha : algebraicDimension E X = 0) (hα : α ≠ 0) (h : wedge e α β = 0) :
    ∃ c : ℂ, c • α = β :=
  (wedge_eq_zero_iff_smul ha e hα).mp h

end HolomorphicOneFormTests

section AlgebraicDimensionZeroForms

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)

include ha d

example : Module.rank ℂ (holomorphicOneForms E X) ≤ 2 :=
  rank_holomorphicOneForms_le_two ha d

example : FiniteDimensional ℂ (holomorphicOneForms E X) :=
  finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d

end AlgebraicDimensionZeroForms

section AlgebraicDimensionZeroParts

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (ha : algebraicDimension E X = 0) (hm : IsMinimalSurface E X)
  (hk : kodairaDimension E X ≠ ⊥)
  {ι κ : Type*} {L : LineCocycle E X ι} {s : L.sections} (hs : s ≠ 0)
  (A : LineCocycle E X κ)

include ha

include hs in
example : 0 ≤ (canonicalLine E X).intersectionNumber hm.dimension L :=
  hm.canonical_nonneg_of_algebraicDimension_zero ha hs

include hk in
example : A.intersectionNumber hm.dimension (canonicalLine E X) = 0 :=
  hm.canonical_intersection_eq_zero ha hk A

include hk in
example (M : MinimalModel E X) : canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  M.canonicalSquare_of_algebraicDimension_zero ha hk

include hm in
example {s : ((canonicalLine E X).power 3).sections} (h : s ≠ 0) :
    arithmeticGenus s = 1 := hm.arithmeticGenus_canonicalPower ha (by decide) h

example (d : finrank ℂ E = 2) (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0)
    (h : L.intersectionNumber d L = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections),
      DividesSection t s ∧ IsConnected {x | t.val x = 0} ∧ J.intersectionNumber d J = 0 := by
  obtain ⟨μ,J,t,B,hf,hc,hJ⟩ := D.exists_numericallyConnected_part d ha hz h.ge
  exact ⟨μ,J,t,hf,hc.isConnected B d,hJ⟩

include hs in
example (d : finrank ℂ E = 2) (h : 0 ≤ L.intersectionNumber d L) :
    (A.tensor L).holomorphicEulerChar = (L.homLine A).holomorphicEulerChar := by
  rw [holomorphicEulerChar_tensor_of_nonneg d ha hs h,holomorphicEulerChar_homLine_of_nonneg d ha hs h]

include hm in
example {n : ℤ} (hn : 0 < n) {u : ((canonicalLine E X).power n).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    ∃ (μ : Type) (J : LineCocycle E X μ) (t : J.sections), DividesSection t u ∧
      finrank ℂ (moduleCohomology (divisorStructureModule t) 1) = 1 := by
  obtain ⟨μ,J,t,_,hf,_,_,_,_,_,h₁⟩ := hm.exists_genus_one_part ha hn hu hz
  exact ⟨μ,J,t,hf,h₁⟩

end AlgebraicDimensionZeroParts

section AlgebraicDimensionZeroDivisibility

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : L.sections} {t : A.sections} {v : B.sections}
  (ha : algebraicDimension E X = 0) (ht : t ≠ 0)
  {m : ℕ} (hm : 0 < m) {u : (L.power m).sections} (hu : u ≠ 0)

example (hs : s ≠ 0) (h : ∀ x, sectionGerm s x ∣ sectionGerm t x) :
    DividesSection s t :=
  (dividesSection_iff_dvd_sectionGerm (dense_nonzero hs)).mpr h

example (hs : s ≠ 0) (h : DividesSection (L.powSection s 4) (A.powSection t 4)) :
    DividesSection s t :=
  (dividesSection_pow_iff_of_dense (dense_nonzero hs) (by decide : 0 < 4)).mp h

include ha ht

example (e : A.picardClass = B.picardClass) : DividesSection t v :=
  dividesSection_of_picardClass_eq ha ht v e

include hm hu

example (he : A.picardClass * L.picardClass = B.picardClass) : DividesSection t v :=
  dividesSection_of_effective_power ha ht v he hm hu

example (hv : v ≠ 0) (he : A.picardClass * L.picardClass = B.picardClass) :
    ∃ a : L.sections, a ≠ 0 :=
  exists_section_of_effective_power_difference ha ht hv he hm hu

example (h : Subsingleton L.sections) :
    Subsingleton ((L.tensor A).power ((m : ℤ) + 1)).sections :=
  subsingleton_adjoint_successor ha hm hu ht h

end AlgebraicDimensionZeroDivisibility

section FullDivisorPowers

open LineCocycle CategoryTheory TopologicalSpace

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {x : X} {U : Opens X}
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ} {s : L.sections}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

example (hx : x ∈ U) (a : K.sectionsOn U) :
    (K.power 3).stalkEquiv x
      (moduleGerm (K.power 3).moduleSheaf hx ((K.restrict U).powSection a 3)) =
    (K.stalkEquiv x (moduleGerm K.moduleSheaf hx a)) ^ 3 :=
  stalkEquiv_powSectionOn hx a 3

example {a b : holomorphicGerms E x}
    (h : divisorGerm (L.powSection s 2) K x a = divisorGerm (L.powSection s 2) K x b) :
    divisorGerm (L.powSection s 2) (K.power 3) x (a ^ 3) =
      divisorGerm (L.powSection s 2) (K.power 3) x (b ^ 3) :=
  divisorGerm_pow_eq_of_eq h 3

example (u : moduleCohomology (divisorModule s K) 0) :
    ∃ v : moduleCohomology (divisorModule s (K.power 0)) 0,
      ∀ x, divisorGerm s (K.power 0) x 1 = cohomologyZeroGerm _ x v := by
  obtain ⟨v,hv,_⟩ := existsUnique_divisorSection_power u 0
  refine ⟨v,fun x ↦ ?_⟩
  obtain ⟨a,ha⟩ := surjective_divisorGerm s K x (cohomologyZeroGerm _ x u)
  have hz := hv x a ha
  rw [pow_zero] at hz
  exact hz

example (h : Nonempty (divisorStructureModule (L.powSection s 2) ≅
    divisorModule (L.powSection s 2) K)) (n : ℕ) :
    Nonempty (divisorStructureModule (L.powSection s 2) ≅
      divisorModule (L.powSection s 2) (K.power n)) :=
  trivial_divisorModule_power h n

end FullDivisorPowers

section FullDivisorCohomology

open LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {A : LineCocycle E X ν} {s : L.sections}
  (d : finrank ℂ E = 2)
  (D : IsCompactDivisor s)

include D

example : finrank ℂ (moduleCohomology (divisorModule s K) 1) ≤
    finrank ℂ (K.cohomology 1) + finrank ℂ ((L.homLine K).cohomology 2) :=
  D.finrank_one_le_ambient K

include d

example (h : Subsingleton (K.cohomology 2)) : Subsingleton ((L.tensor K).cohomology 2) :=
  subsingleton_cohomology_two_of_twist d D.dense (L.picardClass_tensor K).symm h

example (h : (K.tensor L).intersectionNumber d L = 0) (hg : arithmeticGenus s = 1) :
    moduleIndex01 (K.tensor L).moduleSheaf + (finrank ℂ ((K.tensor L).cohomology 2) : ℤ) =
      moduleIndex01 K.moduleSheaf + (finrank ℂ (K.cohomology 2) : ℤ) := by
  rw [three_terms_tensor_section d D.dense,h,hg]
  norm_num

variable (hc : D.IsNumericallyConnected d) (hg : arithmeticGenus s = 1)

include hc hg

example (hz : ∀ j, (D.componentDivisor j).degree d K = 0)
    (hlt : finrank ℂ (K.cohomology 2) < finrank ℂ ((L.homLine K).cohomology 2)) (n : ℕ) :
    Nonempty (divisorStructureModule s ≅ divisorModule s (K.power n)) :=
  trivial_divisorModule_power (D.trivial_of_drop_two d K hc hg hz hlt) n

example (h : Nonempty (divisorStructureModule s ≅ divisorModule s K))
    (n : ℕ) (hz : Subsingleton ((L.homLine (K.power n)).cohomology 2)) :
    0 < finrank ℂ ((K.power n).cohomology 1) :=
  D.finrank_one_pos_of_trivial d _ hc hg (trivial_divisorModule_power h n) hz

end FullDivisorCohomology

section AlgebraicDimensionZeroAdjunction

open LineCocycle CategoryTheory

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (hs : s ≠ 0) (hF : 0 ≤ F.intersectionNumber hm.dimension F)
  {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)

include hs in
example (hz : ∃ x, s.val x = 0) :
    Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X)) :=
  subsingleton_hom_tensor_of_zero hs hz _

include hm ha hs hF hp hu

example (D : IsCompactDivisor s) (j : ↥(divisorComponents s)) :
    (D.componentDivisor j).degree hm.dimension ((canonicalLine E X).tensor F) = 0 :=
  hm.component_adjoint_degree_zero ha (kodairaDimension_ne_bot_iff_exists_section.mpr
    ⟨m,hp,u,hu⟩) hs hF D j

example (D : IsCompactDivisor s) (hc : D.IsNumericallyConnected hm.dimension)
    (hlt : finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) <
      finrank ℂ ((canonicalLine E X).cohomology 2)) :
    Nonempty (divisorStructureModule s ≅
      divisorModule s (((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ)))) :=
  hm.trivial_adjoint_powers_of_drop ha
    (kodairaDimension_ne_bot_iff_exists_section.mpr ⟨m,hp,u,hu⟩) hs hF D hc hlt _

example (D : IsCompactDivisor s) (hc : D.IsNumericallyConnected hm.dimension)
    (h₂ : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hle : finrank ℂ ((canonicalLine E X).cohomology 1) ≤ finrank ℂ ((canonicalLine E X).cohomology 2))
    (hz : Subsingleton (((canonicalLine E X).tensor F).cohomology 2)) :
    Nontrivial (canonicalLine E X).sections := by
  obtain ⟨t,ht⟩ := hm.exists_canonical_section_of_adjoint_vanishing ha hs hF hp hu D hc h₂ hle hz
  exact nontrivial_of_ne t 0 ht

end AlgebraicDimensionZeroAdjunction

section AlgebraicDimensionZeroObstruction

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
  (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1)

include hm ha h₂

example {s : ((canonicalLine E X).power 1).sections} (hs : s ≠ 0)
    (hz : ∃ x, s.val x = 0) (hq : finrank ℂ ((canonicalLine E X).cohomology 1) = 0) :
    ∃ (μ : Type) (A : LineCocycle E X μ), 0 < finrank ℂ (A.cohomology 2) ∧
      Subsingleton (A.Hom (canonicalLine E X)) := by
  have hb := (canonicalLine E X).finrank_sections_le_one_of_algebraicDimension_zero ha
  obtain ⟨_,F,_,_,_,_,_,hpos,h0⟩ := hm.exists_adjoint_obstruction ha
    (by omega) (by omega) (m := 1) (by decide) hs hz
  exact ⟨_,(canonicalLine E X).tensor F,hpos,h0⟩

example (hk : kodairaDimension E X ≠ ⊥) (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (hq : finrank ℂ ((canonicalLine E X).cohomology 1) = 1) :
    (canonicalLine E X).IsTorsion ∨ ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) :=
  hm.torsion_or_top_degree_discrepancy ha (by omega) (by omega) hk

end AlgebraicDimensionZeroObstruction

section MeromorphicFiniteCover

open meromorphicFunctions

variable {E : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℂ,E) ∞ N] {p : M → N}
  {d : ℕ}
  [ConnectedSpace M] [ConnectedSpace N]
  (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)

example (x : M) (a : holomorphicGerms E (p x)) :
    meromorphicGerms.pullbackEquiv (hp x) (holomorphicGerms.toFraction E (p x) a) =
      holomorphicGerms.toFraction E x (holomorphicGerms.pullback (hp x).contMDiffAt a) :=
  meromorphicGerms.pullbackEquiv_toFraction (hp x) a

example (h : Function.Surjective p) (x : M) (f : meromorphicFunctions E N) :
    meromorphicGerms.pullbackEquiv (hp x) (f.val (p x)) =
      (pullback hp.contMDiff h f).val x :=
  meromorphicGerms.pullbackEquiv_eq_of_isPullback (hp x)
    (isPullback_pullback hp.contMDiff h f)

example (u : meromorphicFunctions E M) (x : M) :
    meromorphicGerms.pullbackEquiv (hp x) (sheetGerm hp u (y := p x) ⟨x, rfl⟩) = u.val x :=
  pullbackEquiv_sheetGerm hp u x

example (e e' : ∀ z, Fin d ≃ {x : M // p x = z}) (u : meromorphicFunctions E M) :
    sheetPolynomialFamily hp u e = sheetPolynomialFamily hp u e' :=
  sheetPolynomialFamily_eq hp u e e'

example (hs : HasLocalSheets E p 5) (h : Function.Surjective p) (u : meromorphicFunctions E M) :
    ∃ P : Polynomial (meromorphicFunctions E N), P.Monic ∧ P.natDegree = 5 ∧
      P.eval₂ (pullback hp.contMDiff h).toRingHom u = 0 :=
  exists_monic_eval₂_pullback hp hs u h

example (hs : HasLocalSheets E p d) (h : Function.Surjective p) :
    (pullback hp.contMDiff h).toRingHom.IsIntegral :=
  hs.isIntegral_meromorphicPullback hp h

include hp in
example (hs : HasLocalSheets E p d) (h : Function.Surjective p)
    (ha : algebraicDimension E M = 0) : algebraicDimension E N = 0 :=
  (hs.algebraicDimension_eq hp h).symm.trans ha

include hp in
example [CompactSpace M] [T2Space M] [T2Space N] (ha : algebraicDimension E N = 0)
    (u : meromorphicFunctions E M) : ∃ c : ℂ, algebraMap ℂ _ c = u := by
  have ha' := (algebraicDimension_eq_of_compact_localDiffeomorph hp).trans ha
  exact (algebraicDimension_eq_zero_iff E M).mp ha' u

end MeromorphicFiniteCover

section AlgebraicDimensionZeroCovers

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  (ha : algebraicDimension E X = 0) (d : finrank ℂ E = 2)

include ha in
example : ¬ IsEllipticSurface E X :=
  not_isEllipticSurface_of_algebraicDimension_zero ha

include ha in
example : ¬ IsSecondaryKodairaSurface E X :=
  fun h ↦ not_isKodairaSurface_of_algebraicDimension_zero ha (.inr h)

include d ha in
example (h : HasTorusCover E X) : IsComplexTorus E X :=
  (hasTorusCover_iff_of_algebraicDimension_le_one d (by simp [ha])).mp h

include d ha in
example {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [ConnectedSpace Y]
    [CompactSpace Y] [T2Space Y] {p : Y → X}
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (h : IsComplexTorus E Y) :
    canonicalOrder E X = 1 :=
  ((isComplexTorus_iff_of_cover_of_algebraicDimension_le_one d
    (by simp [ha]) hp).mp h).canonicalOrder_eq_one

include d ha in
example (ht : canonicalOrder E X = 3) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCoveringMap p ∧ (∀ x, Nat.card {y : Y // p y = x} = 3) ∧
      canonicalOrder E Y = 1 ∧ algebraicDimension E Y = 0 ∧ ¬ IsComplexTorus E Y := by
  obtain ⟨Y,t,c,m,hY,p,_,_,hc,_,_,hn,_,ho,ha',_,_,hT⟩ :=
    exists_canonical_cover_of_algebraicDimension_zero d ha (by omega)
  refine ⟨Y,t,c,m,hY,p,hc,fun x ↦ (hn x).trans ht,ho,ha',fun h ↦ ?_⟩
  have he := (hT.mp h).canonicalOrder_eq_one
  omega

include ha in
example (hm : IsMinimalSurface E X) (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : finrank ℂ (canonicalLine E X).sections = 1)
    (h₁ : finrank ℂ ((canonicalLine E X).cohomology 1) = 0)
    (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1) (h : ¬ IsK3Surface E X) :
    ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) :=
  (hm.k3_or_top_degree_discrepancy ha (by omega) hq (by omega)).resolve_left h

include ha in
example (hm : IsMinimalSurface E X) (hb : firstBettiNumber X = 1)
    (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (h₁ : finrank ℂ ((canonicalLine E X).cohomology 1) = 1)
    (h₂ : finrank ℂ ((canonicalLine E X).cohomology 2) = 1)
    (h : ¬ IsClassVII E X) (hz : canonicalOrder E X = 0) :
    ∃ (μ : Type) (A : LineCocycle E X μ),
      finrank ℂ (A.Hom (canonicalLine E X)) < finrank ℂ (A.cohomology 2) := by
  rcases (hm.classVII_or_cyclic_cover_or_top_degree_discrepancy ha (by omega)
    (by omega) hb hg).resolve_left h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,hn,_⟩ | he
  · omega
  exact he

end AlgebraicDimensionZeroCovers

section IndependentPeriodsInDimensionZero

open CategoryTheory ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [CompactSpace X] [T2Space X]
  (ha : algebraicDimension E X = 0)

example (t : Hs (GX (TopCat.of X) ℤ) 1) :
    rationalToHolomorphic E X 1
      (RationalCohomology.ofIntegralSheaf (locallyContractible_of_real_model E X) 1 t) =
      integralHolomorphicClass E X 1 t :=
  rationalToHolomorphic_ofIntegralSheaf E _ 1 t

include ha

example {x y : Hs (GX (TopCat.of X) ℤ) 1}
    (he : (-Complex.I) • integralHolomorphicClass E X 1 x = integralHolomorphicClass E X 1 y) :
    x = 0 ∧ y = 0 :=
  integral_periods_eq_zero_of_im_ne_zero ha (by simp) he

example {x y : RationalCohomology X 1}
    (he : Complex.I • rationalToHolomorphic E X 1 x = rationalToHolomorphic E X 1 y) :
    x = 0 ∧ y = 0 :=
  rational_periods_eq_zero_of_im_ne_zero ha (by simp) he

example {x y : RationalCohomology X 1} (hi : LinearIndependent ℚ ![x,y]) :
    LinearIndependent ℂ ![rationalToHolomorphic E X 1 x, rationalToHolomorphic E X 1 y] := by
  have h := linearIndependent_pair_rationalToHolomorphic ha hi
  simpa only [linearIndependent_fin2, Function.comp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] using h

example (hb : firstBettiNumber X = 3) :
    2 ≤ finrank ℂ (holomorphicCohomology E X 1) :=
  two_le_irregularity_of_algebraicDimension_zero ha (by rw [hb]; norm_num)

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) :
    firstBettiNumber X ≤ 1 :=
  firstBettiNumber_le_one_of_irregularity_le_one ha hq.le

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    {V : Type} [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] holomorphicCohomology E X 1)
    (hlift : ∀ i, rationalToHolomorphic E X 1 (v i) ∈ LinearMap.range f) :
    Function.Surjective f := by
  apply LinearMap.range_eq_top.mp
  rw [eq_top_iff, ← span_pair_rationalToHolomorphic ha hq hv]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr hlift)

end IndependentPeriodsInDimensionZero

section FullPeriodColumns

open CategoryTheory ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable {V : Type} [AddCommGroup V] [Module ℂ V]

example (b : Basis (Fin 4) ℝ V) (c : Basis (Fin 2) ℂ V) (j : Fin 2) :
    (∑ i, periodCoordinates b c i j • b i) = 0 := sum_periodCoordinates_smul b c j

example (b : Basis (Fin 4) ℝ V) (c : Basis (Fin 2) ℂ V) :
    LinearIndependent ℝ (periodCoordinates b c) := linearIndependent_periodCoordinates b c

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (n : Fin 4 → ℤ) :
    periodColumns b n ∈ Submodule.span ℤ (Set.range b) := periodColumns_mem b n

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X] [CompactSpace X]

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (j : Fin 2)
    (x : Fin 4 → Hs (GX (TopCat.of X) ℤ) 1)
    (h : (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0) :
    constantHolomorphicClass E X (columnCoordinate b j) 1 (integralTupleClass x) = 0 :=
  vanishing_columnCoordinate b x j h

example (hb : 3 ≤ firstBettiNumber X) :
    ∃ x : Fin 3 → Hs (GX (TopCat.of X) ℤ) 1,
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) :=
  exists_independent_integral_periods E (by simpa using hb)

example [FiniteDimensional ℂ E] (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : 2 ≤ firstBettiNumber X) :
    ∃ (x : Fin 2 → Hs (GX (TopCat.of X) ℤ) 1) (b : Basis (Fin 2) ℝ (Fin 1 → ℂ)),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (x i)) ∧
      ∀ j, (∑ i, b i j • integralHolomorphicClass E X 1 (x i)) = 0 :=
  exists_full_period_basis E hq (by simpa using hb)

example [FiniteDimensional ℂ E] (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : 4 ≤ firstBettiNumber X) :
    ∃ (b : Basis (Fin 4) ℝ (Fin 2 → ℂ))
        (u : Hs (GX (TopCat.of X) (Fin 4 → ℤ)) 1),
        (∀ j, constantHolomorphicClass E X (columnCoordinate b j) 1 u = 0) ∧
        ∀ f : (Fin 2 → ℂ) →ₗ[ℝ] ℝ,
          constantHolomorphicClass E X
            (Complex.ofRealHom.toAddMonoidHom.comp
              (f.toAddMonoidHom.comp (periodColumns b).toAddMonoidHom)) 1 u = 0 → f = 0 :=
  exists_full_period_class hq (by norm_num; exact hb)

end FullPeriodColumns

section PeriodLifts

open CategoryTheory TopologicalSpace ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X} {P : Type} [AddCommGroup P]

example (k : P →+ ℂ) (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) P) U 1)
    (hz : d (GX (TopCat.of X) P) U 1 z = 0)
    (h : constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) = 0) :
    ∃ g : X → X → ℂ, (∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x :=
  (constantHolomorphicClass_eq_zero_iff_primitive k hu z hz).mp h

example (k : P →+ ℂ) (hu : iSup U = ⊤) (z : A (GX (TopCat.of X) P) U 1)
    (hz : d (GX (TopCat.of X) P) U 1 z = 0)
    (g : X → X → ℂ) (hg : ∀ i x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (g i) x)
    (he : ∀ i j x, x ∈ U i → x ∈ U j → k (Transition.value z i j x) = g j x - g i x) :
    constantHolomorphicClass E X k 1 (kappa (GX (TopCat.of X) P) 1 hu (cl z hz)) = 0 :=
  (constantHolomorphicClass_eq_zero_iff_primitive k hu z hz).mpr ⟨g, hg, he⟩

variable [FiniteDimensional ℂ E] [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 4 ≤ firstBettiNumber X)

include hq hb

example :
    ∃ (b : Basis (Fin 4) ℝ (Fin 2 → ℂ)) (U : X → Opens X)
        (g : X → X → Fin 2 → ℂ), (∀ i, i ∈ U i) ∧
      (∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x) ∧
      (∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :=
  let ⟨b,U,g,hU,hg,hl,_⟩ := exists_full_period_lifts hq (by norm_num; exact hb)
  ⟨b,U,g,hU,hg,hl⟩

example : ∃ (U : X → Opens X) (g : X → X → Fin 2 → ℂ), (∀ i, i ∈ U i) ∧
    ∀ f : (Fin 2 → ℂ) →ₗ[ℝ] ℝ, (∀ i x, x ∈ U i →
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ (f (g i y) : ℂ)) x) → f = 0 :=
  let ⟨_,U,g,hU,_,_,hs⟩ := exists_full_period_lifts hq (by norm_num; exact hb)
  ⟨U,g,hU,hs⟩

end PeriodLifts

section PeriodForms

open TopologicalSpace Filter holomorphicOneForms
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example {u : X → ℂ} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ u y ∧ mvfderiv 𝓘(ℂ,E) u y = 0) :
    ∀ᶠ y in 𝓝 x, u y = u x :=
  eventually_eq_of_mvfderiv_zero h

example (b : Basis (Fin 4) ℝ (Fin 2 → ℂ))
    (U : X → Opens X) (g : X → X → Fin 2 → ℂ) (hU : ∀ i, i ∈ U i)
    (hg : ∀ i j x, x ∈ U i → ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ g i y j) x)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :
    ∃ α : Fin 2 → holomorphicOneForms E X, ∀ i j x, x ∈ U i →
      (α j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ g i y j) x :=
  exists_differential_of_lattice_lifts hU hg hl

example {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ α : Fin q → holomorphicOneForms E X, LinearIndependent ℂ α := by
  obtain ⟨_,_,_,α,_,_,_,_,hα⟩ := exists_independent_period_lifts hq hb
  exact ⟨α,hα⟩

variable (ha : algebraicDimension E X = 0)

include ha

example (e : Basis (Fin 2) ℂ E) {α : Fin 2 → holomorphicOneForms E X}
    (hα : LinearIndependent ℂ α) : wedge e (α 0) (α 1) ≠ 0 :=
  wedge_ne_zero_of_linearIndependent ha e hα

example (e : Basis (Fin 2) ℂ E) (ht : canonicalOrder E X = 1)
    {α : Fin 2 → holomorphicOneForms E X} (hα : LinearIndependent ℂ α) (x : X) :
    (α 0).val x (e 0) * (α 1).val x (e 1) ≠ (α 0).val x (e 1) * (α 1).val x (e 0) :=
  sub_ne_zero.mp (wedge_nowhere_zero_of_linearIndependent ha e (by omega) hα x)

example (d : finrank ℂ E = 2) (hq : finrank ℂ (holomorphicCohomology E X 1) = 3)
    (hb : 6 ≤ firstBettiNumber X) : False := by
  have := irregularity_le_two_of_full_periods ha d hq (by norm_num; exact hb)
  omega

example (d : finrank ℂ E = 2) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : firstBettiNumber X = 4) : ∃ s : canonicalPower E X 1, s ≠ 0 :=
  exists_canonical_section_of_full_periods ha d hq hb.ge

end PeriodForms

section FullPeriodTorus

open TopologicalSpace Filter
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (e : Basis (Fin 2) ℂ E) {g : X → Fin 2 → ℂ} {x : X}
    (h : ∀ᶠ y in 𝓝 x, ∀ j, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun w ↦ g w j) y)
    (hw : planeWedge e (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 0) x).toLinearMap
      (mvfderiv 𝓘(ℂ,E) (fun y ↦ g y 1) x).toLinearMap ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ g x :=
  isLocalDiffeomorphAt_of_planeWedge e h hw

example {U : X → Opens X} (b : Basis (Fin 4) ℝ E) (g : X → X → E)
    (hU : ∀ i, i ∈ U i)
    (hg : ∀ i, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (g i) i)
    (hl : ∀ i k x, x ∈ U i → x ∈ U k → g k x - g i x ∈ Submodule.span ℤ (Set.range b)) :
    IsComplexTorus E X :=
  isComplexTorus_of_lattice_lifts (ContinuousLinearEquiv.refl ℂ E) b g hU hg hl

variable (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)

include d ha

example (ht : canonicalOrder E X = 1) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hb : firstBettiNumber X = 4) : IsComplexTorus E X :=
  isComplexTorus_of_algebraicDimension_zero_of_full_periods d ha (by omega) hq hb.ge

example (ht : 0 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2)
    (hb : 4 ≤ firstBettiNumber X) : canonicalOrder E X = 1 :=
  ((isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨ht,hb⟩).canonicalOrder_eq_one

example (ht : 0 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2)
    (hb : 4 ≤ firstBettiNumber X) : firstBettiNumber X = 4 :=
  ((isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨ht,hb⟩).firstBettiNumber_surface d

example (ht : 1 < canonicalOrder E X) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 2) :
    firstBettiNumber X < 4 := by
  by_contra! hb
  have h := (isComplexTorus_iff_of_irregularity_le_two d ha hq).mpr ⟨by omega,hb⟩
  exact ht.ne h.canonicalOrder_eq_one.symm

end FullPeriodTorus

section RationalCupInDimensionThree

variable {U W : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup W] [Module ℚ W]
  {F : U →ₗ[ℚ] U →ₗ[ℚ] W} (e : Basis (Fin 3) ℚ U) (h : F.IsAlt)

include h in
example (b c : ℚ) :
    F ((2 : ℚ) • e 0 - b • e 2) (e 1 - (c / 2) • e 2) =
      (2 : ℚ) • F (e 0) (e 1) + b • F (e 1) (e 2) + c • F (e 2) (e 0) :=
  alternating_three_product e h (by norm_num) b c

include h in
example (he : F (e 1) (e 2) + F (e 2) (e 0) = 0) :
    ∃ v : Fin 2 → U, LinearIndependent ℚ v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_three_product_relation e h 0 1 1 (by simp) (by simpa using he)

include h in
example (he : ¬ LinearIndependent ℚ ![F (e 0) (e 1), F (e 1) (e 2), F (e 2) (e 0)]) :
    ∃ v : Fin 2 → U, LinearIndependent ℚ v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_dependent_cyclic_products e h he

variable {X : Type} [TopologicalSpace X]

example (x : RationalCohomology X 1) : rationalCup X 1 1 x x = 0 :=
  (isAlt_rationalCup_one X).self_eq_zero x

example (hb : firstBettiNumber X = 3) :
    Nonempty (Basis (Fin 3) ℚ (RationalCohomology X 1)) :=
  nonempty_rationalCohomology_basis_of_bettiNumber (by simpa using hb)

example (hb : firstBettiNumber X = 3) (S : Submodule ℚ (RationalCohomology X 2))
    [FiniteDimensional ℚ S] (hd : finrank ℚ S ≤ 2)
    (hs : ∀ x y, rationalCup X 1 1 x y ∈ S) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_rationalCup_span_lt_three hb S (by omega) hs

example (b : Basis (Fin 3) ℚ (RationalCohomology X 1))
    (a c : ℂ) (he : ∀ z : IntegralHomology X 2, let w := IntegralHomology.toRational X 2 z
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 0) (b 1)) w • (1 : ℂ) +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 1) (b 2)) w • a +
      RationalCohomology.periods X 2 (rationalCup X 1 1 (b 2) (b 0)) w • c = 0) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_evaluated_rationalCup_relation b 1 a c (.inl one_ne_zero) he

end RationalCupInDimensionThree

section ConjugatePeriods

open scoped ComplexConjugate

example {u v : Fin 3 → ℂ} (hi : LinearIndependent ℂ ![u,v])
    (h₀ : u 0 * v 1 = u 1 * v 0) (h₁ : u 1 * v 2 = u 2 * v 1) :
    u 2 * v 0 ≠ u 0 * v 2 :=
  sub_ne_zero.mp ((exists_ne_zero_minor_three hi).resolve_left (by simp [h₀]) |>.resolve_left
    (by simp [h₁]))

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X]
  (e : Basis (Fin 3) ℚ (RationalCohomology X 1))

omit [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
    [CompactSpace X] [T2Space X] in
example {u v : Fin 3 → ℝ} (hi : LinearIndependent ℝ ![u,v])
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
      (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) • (u i * v j)) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 :=
  exists_pair_of_rationalCup_relation_over_field e hi he

example [PreconnectedSpace X] (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] :=
  exists_independent_conjugate_relation e.linearIndependent (by simp [hq])

omit [FiniteDimensional ℂ E] in
example [PreconnectedSpace X] {u : Fin 3 → ℂ} (hn : u ≠ 0)
    (hu : (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0)
    (he : ∀ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) = 0) :
    ∃ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w ∧
      rationalCup X 1 1 (w 0) (w 1) = 0 :=
  exists_pair_of_zero_conjugate_period e hn hu he

example [ConnectedSpace X] (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hc : ∀ w : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ w →
      rationalCup X 1 1 (w 0) (w 1) ≠ 0) :
    ∃ u : Fin 3 → ℂ, u ≠ 0 ∧ (∑ i, u i • rationalToHolomorphic E X 1 (e i)) = 0 ∧
      LinearIndependent ℂ ![u,fun i ↦ conj (u i)] ∧
      ∃ z : IntegralHomology X 2, (∑ i, ∑ j, RationalCohomology.periods X 2
        (rationalCup X 1 1 (e i) (e j)) (IntegralHomology.toRational X 2 z) •
          (u i * conj (u j))) ≠ 0 := by
  refine (exists_basis_zero_cup_or_conjugate_period e ha hq).resolve_left ?_
  rintro ⟨w,hw,h,_,_⟩
  exact hc w hw h

end ConjugatePeriods

section RationalCupOnSimplices

open CategoryTheory ANNS.AlgebraicTopology
open ANNS.Integral.ChainCohomology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial
open HomologicalComplex
open ComplexGeometry.Singular

variable {X : Type} [TopologicalSpace X] (n : ℕ)

example (x : RationalCohomology X n) :
    rationalCohomologyEquiv X n (rationalCochainCoordinates X n x) = rationalCochainEquiv X n x :=
  rationalCohomologyEquiv_coordinates X n x

example (φ : (rationalCochains X).cycles n) (s : (singularSet X) _⦋n⦌) :
    (rationalCocycle φ).val s = ((rationalCochains X).iCycles n φ).hom
      ((singularSet X).ιChainComplex (R := ModuleCat.of ℚ ℚ) s 1) :=
  rationalCocycle_apply φ s

example (φ : (rationalCochains X).cycles n) :
    ordinaryClass (TopCat.of X) ℚ n (rationalCocycle φ) =
      rationalCochainEquiv X n ((rationalCochains X).homologyπ n φ) :=
  ordinaryClass_rationalCocycle φ

example (a b : (rationalCochains X).cycles 1) (s : (singularSet X) _⦋2⦌) :
    (rationalCocycle (rationalCupCycles a b)).val s =
      (rationalCocycle a).val ((singularSet X).δ 2 s) *
      (rationalCocycle b).val ((singularSet X).δ 0 s) :=
  rationalCocycle_cup_one a b s

example {A : Type} [AddCommGroup A] (a : SC (G := A) (singularSet X) 1)
    (h : ordinaryClass (TopCat.of X) A 1 a = 0) :
    ∃ v : Cochain (singularSet X) A 0, differential (singularSet X) A 0 v = a.val :=
  exists_cochain_of_ordinaryClass_zero a h

example (x : RationalCohomology X 1) :
    ∃ (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      ordinaryClass (TopCat.of X) ℚ 1 a = ordinaryClass (TopCat.of X) ℚ 1 b ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s) := by
  obtain ⟨a,b,w,ha,hb,hw⟩ := exists_cochain_of_rationalCup_zero ((isAlt_rationalCup_one X).self_eq_zero x)
  exact ⟨a,b,w,ha.trans hb.symm,hw⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (z : Fin 2 → SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1),
      LinearIndependent ℂ (fun i ↦ singularToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom 1
        (ordinaryClass (TopCat.of X) ℚ 1 (z i))) ∧
      ∀ s, differential (singularSet X) ℚ 1 w s =
        (z 0).val ((singularSet X).δ 2 s) * (z 1).val ((singularSet X).δ 0 s) := by
  obtain ⟨z,w,hi,_,hw⟩ := exists_spanning_cocycles_of_rationalCup_zero ha hq hv hc
  exact ⟨z,w,hi,hw⟩

end RationalCupOnSimplices

section TwistedEdgeCocycles

open CategoryTheory TopologicalSpace ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open ANNS.Integral.SimplicialCochains
open scoped Simplicial
open ComplexGeometry.Singular

section

variable {X : Type} [TopologicalSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

example [ContractibleSpace X] :
    ∃ g : X → ℚ, ∀ s, g (edgeEquiv X s 1) - g (edgeEquiv X s 0) = a.val s :=
  exists_edgePrimitive a

include hw in
example (U : Set X) [ContractibleSpace U] :
    ∃ g k l : X → ℚ, IsEdgePrimitiveOn U a.val g ∧ IsEdgePrimitiveOn U b.val k ∧
      IsEdgePrimitiveOn U (fun s ↦ w s - g (edgeEquiv X s 0) * b.val s) l :=
  exists_cup_primitives a b w hw U

example [LocallyPathConnectedSpace X] {U V : Opens X} {f g : X → ℚ}
    (hf : IsEdgePrimitiveOn U a.val f) (hg : IsEdgePrimitiveOn V a.val g) :
    IsLocallyConstant (fun x : ↥(U ⊓ V) ↦ g x - f x) :=
  IsEdgePrimitiveOn.isLocallyConstant_sub inf_le_left inf_le_right hf hg

end

section

variable {X : TopCat.{0}} {ι : Type} {U : ι → Opens X} [LocallyPathConnectedSpace X]
  (a b : SC (G := ℚ) (singularSet X) 1) (w : Cochain (singularSet X) ℚ 1)
  (hw : ∀ s, differential (singularSet X) ℚ 1 w s =
    a.val ((singularSet X).δ 2 s) * b.val ((singularSet X).δ 0 s))

example {x : A (GX X ℚ) U 1} (hx : d (GX X ℚ) U 1 x = 0) :
    ∃ c, IsTwistedLift x x c :=
  exists_twistedLift_self hx

example (hU : iSup U = ⊤) {f : ι → X → ℚ} (hf : ∀ i, IsEdgePrimitiveOn (U i) a.val (f i)) :
    toSingular hU ℚ 1 (cl (edgeCech hf) (edgeCech_closed hf)) = -ordinaryClass X ℚ 1 a :=
  toSingular_edgeCech hf hU

include hw in
example (hU : iSup U = ⊤) (h : ∀ i, ContractibleSpace ↥(U i)) :
    ∃ (x y : A (GX X ℚ) U 1) (hx : d (GX X ℚ) U 1 x = 0) (hy : d (GX X ℚ) U 1 y = 0),
      toSingular hU ℚ 1 (cl x hx) = -ordinaryClass X ℚ 1 a ∧
      toSingular hU ℚ 1 (cl y hy) = -ordinaryClass X ℚ 1 b ∧
      ∃ c, IsTwistedLift x y c :=
  exists_twistedLift_of_primitive a b w hw hU h

end

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (U : X → Opens X) (hU : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℂ ![rationalCechClass E hU x hx, rationalCechClass E hU y hy] ∧
      Submodule.span ℂ (range ![rationalCechClass E hU x hx, rationalCechClass E hU y hy]) = ⊤ ∧
      (∃ c, IsTwistedLift x x c) ∧ ∃ c, IsTwistedLift x y c :=
  exists_twisted_cech_basis ha hq hv hc

end TwistedEdgeCocycles

section RationalExtensionFrames

open CategoryTheory TopologicalSpace HolomorphicModule

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {i j : ι}

example {p : X} (hi : p ∈ T.domain i) (hj : p ∈ T.domain j) :
    T.entry j i p = -T.entry i j p :=
  T.entry_swap hi hj

example (s : T.sections E V) {p : V}
    (hi : p.val ∈ T.domain i) (hj : p.val ∈ T.domain j) :
    T.first s.val i p = T.first s.val j p + T.entry i j p * (s.val p).2 :=
  T.first_change s.val hi hj

example (h : V ≤ T.domain i) (a b : HolomorphicFunction E V) :
    T.firstFunction h (T.inFrame h a b) = a ∧ T.secondFunction (T.inFrame h a b) = b :=
  ⟨T.firstFunction_inFrame h a b, T.secondFunction_inFrame h a b⟩

example (h : V ≤ T.domain i) (s : T.sections E V) :
    T.inFrame h (T.firstFunction h s) (T.secondFunction s) = s :=
  T.inFrame_first_second h s

example (h : V ≤ T.domain i) (s : onOpen (T.moduleSheaf E) V) :
    ∃ f : Fin 2 → HolomorphicFunction E V,
      (∑ j, f j • restrict (T.moduleSheaf E) h (T.frame E i j)) = s :=
  T.exists_frame_expansion h s

example (i : ι) : IsFreeTuple (T.frame E i) :=
  T.isFreeTuple_frame E i

example (p : X) :
    ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen (T.moduleSheaf E) V),
      IsFreeTuple s :=
  T.exists_isFreeTuple E p

end RationalExtensionFrames

section RationalExtensionQuotient

open CategoryTheory TopologicalSpace

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}

example : T.inclusion E ≫ T.projection E = 0 :=
  T.inclusion_projection E

example (s : T.sections E V) (hs : T.secondFunction s = 0) :
    ∃ g : HolomorphicFunction E V, T.axis g = s :=
  T.exists_axis_of_second_zero s hs

example : (T.shortComplex E).ShortExact :=
  T.shortExact E

variable [IsManifold 𝓘(ℂ,E) ∞ X]

example (s : T.sections E ⊤) (h : T.secondFunction s = 1) :
    rationalCechClass E T.cover T.cocycle T.closed = 0 :=
  T.class_zero_of_lift_one s h

example (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (q : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶ T.moduleSheaf E) :
    q ≫ T.projection E ≠ 𝟙 _ :=
  T.projection_not_split hn q

variable [ConnectedSpace X] [CompactSpace X]

example (f : SheafOfModules.unit (holomorphicStructureSheaf E X) ⟶
    SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = scalarEnd _ c :=
  exists_eq_scalarEnd_unit f

example (hn : rationalCechClass E T.cover T.cocycle T.closed ≠ 0)
    (f : T.moduleSheaf E ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)) :
    ∃ c : ℂ, f = T.projection E ≫ scalarEnd _ c :=
  T.exists_scalar_factorization hn f

end RationalExtensionQuotient

section RationalExtensionCohomology

open TopologicalSpace CategoryTheory Opposite ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open Singular
open HolomorphicModule Function

section

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {y c : A (GX (TopCat.of X) ℚ) T.domain 1}
  (hy : d (GX (TopCat.of X) ℚ) T.domain 1 y = 0)
  (hc : IsTwistedLift (X := TopCat.of X) T.cocycle y c)

example :
    cm T.domain (additiveSheafMap (T.projection E)) 1 (T.liftCochain E y c) =
      cm T.domain (constantToHolomorphic E X (Rat.castHom ℂ).toAddMonoidHom) 1 y :=
  T.projection_liftCochain E y c

include hy hc

example (i j k : ι) (hi : W ≤ T.domain i) (hj : W ≤ T.domain j) (hk : W ≤ T.domain k) :
    edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i j hi hj +
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) j k hj hk =
      edge (additiveSheaf (T.moduleSheaf E)).obj T.domain (T.liftCochain E y c) i k hi hk :=
  T.edge_liftCochain_add E hy hc i j k hi hj hk

example : d (additiveSheaf (T.moduleSheaf E)) T.domain 1 (T.liftCochain E y c) = 0 :=
  T.liftCochain_closed E hy hc

example :
    rationalCechClass E T.cover y hy ∈ LinearMap.range (moduleCohomologyMap 1 (T.projection E)) :=
  T.rationalCechClass_mem_range E hy hc

example (hs : Submodule.span ℂ (range ![rationalCechClass E T.cover T.cocycle T.closed,
      rationalCechClass E T.cover y hy]) = ⊤) :
    Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  T.surjective_projection_one hy ⟨c,hc⟩ hs

end

section

variable {E : Type*} {X ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  (T : RationalExtension X ι) {U V W : Opens X}
  {S : ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}

example (hS : S.ShortExact) (hs : Surjective (moduleCohomologyMap 1 S.g)) :
    Injective (moduleCohomologyMap 2 S.f) :=
  injective_moduleCohomologyMap_succ hS 1 hs

example (hS : S.ShortExact) (hz : Subsingleton (moduleCohomology S.X₁ 3)) :
    Surjective (moduleCohomologyMap 2 S.g) :=
  surjective_moduleCohomologyMap_of_subsingleton hS 2 hz

example [FiniteDimensional ℂ (holomorphicCohomology E X 2)]
    (hs : Surjective (moduleCohomologyMap 1 (T.projection E)))
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    finrank ℂ (moduleCohomology (T.moduleSheaf E) 2) =
      2 * finrank ℂ (holomorphicCohomology E X 2) :=
  T.finrank_two hs hz

end

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  exists_extension_of_rationalCup_zero ha hq hv hc

example (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    {v : Fin 2 → RationalCohomology X 1} (hv : LinearIndependent ℚ v)
    (hc : rationalCup X 1 1 (v 0) (v 1) = 0) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_rationalCup_zero ha hq hz hv hc

end RationalExtensionCohomology

section SmallSecondBetti

open CategoryTheory TopologicalSpace ComplexGeometry.Singular HolomorphicModule

section

variable {X : Type} [TopologicalSpace X]

example (a b c d : (rationalCochains X).cycles 1) :
    rationalCocycle (rationalCupCycles (rationalCupCycles a b) (rationalCupCycles c d)) =
      rationalCocycle (rationalCupCycles a (rationalCupCycles (rationalCupCycles b c) d)) :=
  rationalCocycle_four_edges a b c d

example (x y z : RationalCohomology X 1) :
    rationalCup X 2 2 (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 :=
  rationalCup_repeated_middle x y z

example (μ : RationalHomology X 4) (x y z : RationalCohomology X 1) :
    (TopCat.of X).singularCupPairing ℚ (show 2 + 2 = 4 from rfl) μ
      (rationalCup X 1 1 x y) (rationalCup X 1 1 y z) = 0 :=
  rationalCupPairing_repeated_middle μ x y z

example {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [T2Space X] [ChartedSpace E X] [CompactSpace X]
    (o : HomologicalOrientation X E 4) (h : finrank ℝ E = 4)
    (hb : firstBettiNumber X = 3) (hd : bettiNumber X 2 ≤ 5) :
    ∃ v : Fin 2 → RationalCohomology X 1, LinearIndependent ℚ v ∧
      rationalCup X 1 1 (v 0) (v 1) = 0 :=
  exists_pair_of_rationalCup_zero_of_betti_bounds o h hb hd

end

section

variable {K U W : Type*} [Field K] [AddCommGroup U] [Module K U]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  {B : LinearMap.BilinForm K W} (hb : B.Nondegenerate)

include hb

example {v : Fin 3 → W} (h : ∀ i j, B (v i) (v j) = 0) (hi : LinearIndependent K v) :
    6 ≤ finrank K W :=
  twice_card_le_finrank_of_pairwise_zero hb h hi

example {F : U →ₗ[K] U →ₗ[K] W} (e : Basis (Fin 3) K U) (h : F.IsAlt)
    (hz : ∀ x y z, B (F x y) (F y z) = 0) (hd : finrank K W ≤ 5) :
    ∃ v : Fin 2 → U, LinearIndependent K v ∧ F (v 0) (v 1) = 0 :=
  exists_pair_of_isotropic_cyclic_products e h hb hz hd

end

variable {E : Type} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (h : finrank ℂ E = 2) (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    bettiNumber X 2 ≤ 5 :=
  betti_two_le_five_of_eulerChar h hb he

example (h : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hb : firstBettiNumber X = 3)
    (he : letI := ComplexManifold.finiteCWType X 𝓘(ℂ,E) (n := ∞) (by simp)
      eulerChar X ≤ 1) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_eulerChar h ha hq hz hb he

end SmallSecondBetti

section CurveParameterIndex

open Function CategoryTheory holomorphicGerms
open scoped moduleStalk

section

variable {k A B C : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  {a : A →ₗ[k] A} {b : B →ₗ[k] B} {c : C →ₗ[k] C}
  {i : A →ₗ[k] B} {p : B →ₗ[k] C}
  (hi : i.comp a = b.comp i) (hp : p.comp b = c.comp p)

example (v : A) : quotientMapOfSquare hi (a.range.mkQ v) = b.range.mkQ (i v) :=
  quotientMapOfSquare_mk hi v

example (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b) :
    ∃ δ : LinearMap.ker c →ₗ[k] (A ⧸ a.range),
      Injective δ ∧ Exact δ (quotientMapOfSquare hi) :=
  exists_injective_quotient_boundary hi hp he hi₀ hp₀ hb

example (he : Exact i p) (hi₀ : Injective i) (hp₀ : Surjective p) (hb : Injective b)
    [FiniteDimensional k (A ⧸ a.range)] [FiniteDimensional k (B ⧸ b.range)] :
    finrank k (C ⧸ c.range) + finrank k (A ⧸ a.range) =
      finrank k (B ⧸ b.range) + finrank k c.ker :=
  (finiteDimensional_quotient_index hi hp he hi₀ hp₀ hb).2.2

end

section

variable {k R M : Type*} [Field k] [CommRing R] [Algebra k R] [IsDomain R]
  [AddCommGroup M] [Module R M] [Module k M] [IsScalarTower k R M]
  (ε : R →ₐ[k] k) {t : R} (ht : ∀ u, t ∣ u ↔ ε u = 0)

example {I : Type*} [Fintype I] (e : Basis I R M) :
    (basisSpecialization e ε).ker = (parameterAction k M t).range :=
  ker_basisSpecialization e ε ht

example [Module.Finite R M] [Module.Free R M] :
    finrank k (M ⧸ (parameterAction k M t).range) = finrank R M :=
  (finiteDimensional_quotient_parameterAction M ε ht).2

example [IsPrincipalIdealRing R] [Module.Finite R M] (hn : t ≠ 0) :
    finrank k (M ⧸ (parameterAction k M t).range) =
      finrank R M + finrank k (parameterAction k M t).ker :=
  (finiteDimensional_parameterAction (M := M) ε hn ht).2.2

end

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)} (b : B)

example (I : Ideal (holomorphicGerms ℂ b)) (h : I ≠ ⊥) :
    ∃ n : ℕ, I = Ideal.span {parameter b ^ n} :=
  exists_ideal_eq_parameter_pow I h

example (hf : N.IsFiniteType) : FiniteDimensional ℂ (moduleParameterKernel N b) :=
  (finiteDimensional_moduleParameterKernel b hf).1

example (hf : N.IsFiniteType) :
    finrank ℂ (moduleFiber N b) =
      finrank (holomorphicGerms ℂ b) (moduleStalk N b) + finrank ℂ (moduleParameterKernel N b) :=
  (finiteDimensional_moduleParameterKernel b hf).2.2

end CurveParameterIndex

section CurvePresentationMinors

open holomorphicGerms TopologicalSpace Filter
open scoped Topology

example {R S I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
    [Finite I] [Finite J] (v : J → I → R) :
    finrank S (Submodule.span S (range fun j ↦ algebraMap R S ∘ v j)) =
      finrank R (Submodule.span R (range v)) :=
  finrank_span_coordinates v

example {R I J : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Finite I] [Finite J] {n : ℕ} (A : Matrix I J R) :
    n ≤ A.rank ↔ ∃ (r : Fin n → I) (c : Fin n → J), (A.submatrix r c).det ≠ 0 :=
  le_rank_iff_exists_nonzero_minor_of_pid A

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {U : Opens B} {x : B}

example (hx : x ∈ U) (f : HolomorphicFunction ℂ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U, ofOpen ℂ hy f = 0 ↔ ofOpen ℂ hx f = 0 :=
  eventually_ofOpen_eq_zero_iff hx f

example {I J : Type} [Finite I] [Finite J]
    (A : Matrix I J (HolomorphicFunction ℂ U)) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ U,
      (A.map (ofOpen ℂ hy)).rank = (A.map (ofOpen ℂ hx)).rank :=
  eventually_rank_ofOpen_eq A hx

end CurvePresentationMinors

section CoherentStalkRank

open CategoryTheory holomorphicGerms HolomorphicModule TopologicalSpace Function
open scoped moduleStalk

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)} {U : Opens B}
  {I : Type} [Fintype I] (s : I → onOpen N U)

example (hs : Oka.Stein.Thickening.Generates N s) (x : B) (hx : x ∈ U) :
    Surjective (germCombination s hx) :=
  surjective_germCombination hs hx

example (hc : IsCoherent N) (x : B) (hx : x ∈ U) :
    ∃ (V : Opens B) (e : V ≤ U) (_ : x ∈ V) (J : Type) (_ : Fintype J)
      (A : Matrix I J (HolomorphicFunction ℂ V)), ∀ y : B, ∀ hy : y ∈ V,
        (germCombination s (e hy)).ker =
          Submodule.span (holomorphicGerms ℂ y) (range (A.map (ofOpen ℂ hy)).col) :=
  exists_matrix_of_germ_relations hc s hx

example (hc : IsCoherent N) :
    IsLocallyConstant (fun b : B ↦ finrank (holomorphicGerms ℂ b) (moduleStalk N b)) :=
  isLocallyConstant_finrank_moduleStalk hc

example [PreconnectedSpace B] (hc : IsCoherent N) (b c : B) :
    (finrank ℂ (moduleFiber N b) : ℤ) - finrank ℂ (moduleParameterKernel N b) =
      (finrank ℂ (moduleFiber N c) : ℤ) - finrank ℂ (moduleParameterKernel N c) :=
  finrank_moduleFiber_sub_kernel_eq_of_preconnected hc b c

end CoherentStalkRank

section HigherImageSpecialization

open Function CategoryTheory LineCocycle holomorphicGerms TopologicalSpace
open scoped moduleStalk

section

variable {k A B C D F : Type*} [Field k] [AddCommGroup A] [Module k A]
  [AddCommGroup B] [Module k B] [AddCommGroup C] [Module k C]
  [AddCommGroup D] [Module k D] [AddCommGroup F] [Module k F]
  {i : A →ₗ[k] B} {δ : B →ₗ[k] C} {f : C →ₗ[k] D} {t : F →ₗ[k] D}

example (hi : Exact i δ) (hδ : Exact δ f)
    (e : F ≃ₗ[k] C) (he : f.comp e.toLinearMap = t) :
    ∃ p : B →ₗ[k] t.ker, Exact i p ∧ Surjective p :=
  exists_surjective_exact_to_ker hi hδ e he

end

section

open Oka.Stein.Open Oka.Grauert.Locality OpenImage

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {L M : SheafOfModules.{0} (holomorphicStructureSheaf ℂ B)}
  {U : Opens B} {b : B}

example (hb : b ∈ U) (e : restrict U L ≅ restrict U M) :
    moduleStalk L b ≃ₗ[ℂ] moduleStalk M b :=
  onStalkEquiv hb e

example (g : L ⟶ M) (hb : b ∈ U) (a : HolomorphicFunction ℂ U) (e : restrict U M ≅ restrict U L)
    (h : e.hom ≫ (resF U _).map g = (localScalar a).app (restrict U M)) :
    ∃ σ : moduleStalk M b ≃ₗ[ℂ] moduleStalk L b,
      ∀ v, moduleStalkMap b g (σ v) = ofOpen ℂ hb a • v :=
  exists_stalkEquiv_of_equation g hb a e h

end

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

local notation "s" => fiberDivisorSection hp b
local notation "R" => higherDirectImage hp K.moduleSheaf

example (q : ℕ) :
    ∃ σ : moduleStalk (R q) b ≃ₗ[ℂ]
        moduleStalk (higherDirectImage hp
          (((CurveDivisor.line (CurveDivisor.point b)).pullback hp).homLine K).moduleSheaf q) b,
      (moduleStalkMap b (higherDirectImageMap hp q (contractSection s K).moduleMap)).comp
        σ.toLinearMap = parameterAction ℂ (moduleStalk (R q) b) (parameter b) :=
  exists_fiberLineStalkEquiv hp b K q

example (q : ℕ) :
    Exact (fiberLineRestriction hp b K q) (fiberLineBoundary hp b K hd q) :=
  exact_fiberLineRestriction_boundary hp b K hd q

example (q : ℕ) : Injective (fiberLineBaseChange hp b K hd q) :=
  injective_fiberLineBaseChange hp b K hd q

example (q : ℕ) :
    ∃ δ : moduleCohomology (divisorModule s K) q →ₗ[ℂ] moduleParameterKernel (R (q+1)) b,
      Exact (fiberLineBaseChange hp b K hd q) δ ∧ Surjective δ :=
  exists_exact_fiberLineBaseChange hp b K hd q

example (q : ℕ) :
    finrank ℂ (moduleCohomology (divisorModule s K) q) =
      finrank (holomorphicGerms ℂ b) (moduleStalk (R q) b) +
        finrank ℂ (moduleParameterKernel (R q) b) +
        finrank ℂ (moduleParameterKernel (R (q+1)) b) :=
  finrank_fiberLineCohomology hp b K hd hpr q

example : finrank ℂ (moduleParameterKernel (R 0) b) = 0 :=
  finrank_moduleParameterKernel_zeroImage hp b K hd

end HigherImageSpecialization

section EulerCharacteristicOnFibers

open CategoryTheory LineCocycle holomorphicGerms TopologicalSpace Filter
open scoped moduleStalk

variable {E X B : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B) (K : LineCocycle E X ι)

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  (hd : Dense {x | (fiberDivisorSection hp b).val x ≠ 0})
  [T2Space X] (hpr : IsProperMap p)

example (y : B) :
    ∃ (W : Opens B) (n : ℕ), y ∈ W ∧
      ∀ A : SheafOfModules.{0} (holomorphicStructureSheaf E X), IsCoherent A →
      ∀ q : ℕ, n ≤ q → ∀ z ∈ W, Subsingleton (moduleStalk (higherDirectImage hp A q) z) :=
  exists_higherDirectImage_bound hp hpr y

example {A : SheafOfModules.{0} (holomorphicStructureSheaf E X)} (ha : IsCoherent A)
    (hs : ∀ x, p x ≠ b → Subsingleton (moduleStalk A x)) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology A q) :=
  eventually_subsingleton_cohomology_of_fiber hp hpr ha hs

example : ∀ᶠ n in atTop, moduleEulerChar (divisorModule (fiberDivisorSection hp b) K) =
    ∑ q ∈ Finset.range n, (-1 : ℤ) ^ q *
      finrank (holomorphicGerms ℂ b) (moduleStalk (higherDirectImage hp K.moduleSheaf q) b) :=
  eventually_fiberLineEuler_eq_sum hp b K hd hpr

example [PreconnectedSpace B] (c : B) (hc : Dense {x | (fiberDivisorSection hp c).val x ≠ 0}) :
    moduleEulerChar (divisorModule (fiberDivisorSection hp b) K) =
      moduleEulerChar (divisorModule (fiberDivisorSection hp c) K) :=
  moduleEulerChar_fiberLine_eq hp b K hd hpr c hc

end EulerCharacteristicOnFibers

section ProductAndChernEuler

open LineCocycle Function

attribute [local instance] productCharts isManifold_product

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {ι : Type*} (K : LineCocycle (E × ℂ) (X × B) ι)

example (b : B) (x : X) :
    Injective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,E × ℂ) (fun y : X ↦ (y,b)) x) :=
  injective_mfderiv_product_incl b x

example (b : B) :
    moduleEulerChar (divisorModule (fiberDivisorSection contMDiff_product_snd b) K) =
      (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar :=
  moduleEulerChar_product_slice K b

example [PreconnectedSpace B] (b c : B) :
    (K.pullback (contMDiff_product_incl b)).holomorphicEulerChar =
      (K.pullback (contMDiff_product_incl c)).holomorphicEulerChar :=
  K.holomorphicEulerChar_product_eq b c

variable {κ : Type*} (L : LineCocycle E X ι) (D : LineCocycle E X κ)

example (u : D.LogAtlas) :
    (u.scaling.pullback (contMDiff_product_incl (1 : ℂ))).Iso D := u.scalingOneIso

example (u : D.LogAtlas) :
    (L.tensor D).holomorphicEulerChar = L.holomorphicEulerChar :=
  holomorphicEulerChar_tensor_logAtlas L u

example (h : L.firstChern = D.firstChern) :
    L.holomorphicEulerChar = D.holomorphicEulerChar :=
  holomorphicEulerChar_eq_of_firstChern_eq h

example (h : L.firstChern = 0) :
    L.holomorphicEulerChar = structureEulerChar E X :=
  holomorphicEulerChar_eq_of_firstChern_eq_zero h

end ProductAndChernEuler

section BettiCyclicCovers

open Function LineCocycle

example (A : Type*) [AddCommGroup A] [Module.Finite ℤ A] (h : 0 < finrank ℤ A) :
    ∃ f : A →+ ℤ, Surjective f := by
  obtain ⟨f,z,hz⟩ := exists_integer_functional_eq_one A h
  exact ⟨f, fun n ↦ ⟨n • z, by rw [map_zsmul, hz, smul_eq_mul, mul_one]⟩⟩

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (hb : 0 < firstBettiNumber X) :
    ∃ L : LineCocycle E X X, L.firstChern = 0 ∧
      (L.power 12).IsTrivial ∧ ¬ (L.power 6).IsTrivial ∧ ¬ (L.power 4).IsTrivial := by
  obtain ⟨L,hL,h⟩ := exists_firstChern_eq_zero_orderOf E hb (n := 12) (by decide)
  refine ⟨L,hL,?_⟩
  rw [isTrivial_power_iff,isTrivial_power_iff,isTrivial_power_iff,h]
  decide

example (hb : 0 < firstBettiNumber X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      CompactSpace Y ∧ T2Space Y ∧ IsCoveringMap p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X := by
  obtain ⟨Y,t,c,m,k,p,hY,hT,hp,_,_,hd,hu,_,he⟩ :=
    exists_cyclic_cover_euler_of_firstBettiNumber_pos E hb (n := 3) (by decide)
  exact ⟨Y,t,c,m,k,p,hY,hT,hp,hd,hu,by simpa using he⟩

end BettiCyclicCovers

section FrameExpansion

open Function CategoryTheory CategoryTheory.Limits TopologicalSpace LineCocycle

variable {E G ι : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [Group G] {A : G → X → X} {χ : G →* ℂˣ} {π : X → Y}
  {L : LineCocycle E Y ι} (hπ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ π)
  (v : (L.pullback hπ.contMDiff).sections) (hv : ∀ x, v.val x ≠ 0)
  (hover : ∀ g, π ∘ A g = π) (hχ : ∀ g x, v.val (A g x) = (χ g : ℂ) * v.val x)
variable (hs : Surjective π) (ht : ∀ x y, π x = π y → ∃ g, A g x = y)
variable [Finite G] (ha : ∀ g, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ (A g)) (ha₁ : ∀ x, A 1 x = x)
  (ham : ∀ g h x, A (g * h) x = A g (A h x)) (hinj : Injective χ)

example (i : ℤ) (t : (L.power (-i)).sections) (x : X) :
    ((frameWeightDescent hπ v hv hover hχ hs ht i).symm t).val x =
      v.val x ^ i * t.val (π x) :=
  frameWeightDescent_symm_apply hπ v hv hover hχ hs ht t x

example (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sections) (x : X) :
    ((frameExpansion hπ v hv hover hχ hs ht ha ha₁ ham hinj).symm u).val x =
      ∑ i, v.val x ^ (i.val : ℤ) * (u i).val (π x) :=
  frameExpansion_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj u x

example (U : Opens Y) (u : (i : Fin (Nat.card G)) → (L.power (-(i.val : ℤ))).sectionsOn U)
    (x : openPreimage hπ U) :
    ((frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U).symm u).val x =
      ∑ i, v.val x.val ^ (i.val : ℤ) * (u i).val (openProjection hπ U x) :=
  frameExpansionOn_symm_apply hπ v hv hover hχ hs ht ha ha₁ ham hinj u x

attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts

example (U : Opens Y) (u : (trivial E X).sectionsOn (openPreimage hπ U))
    (i : Fin (Nat.card G)) :
    ((frameDirectImageIso hπ v hv hover hχ hs ht ha ha₁ ham hinj).hom ≫
      biproduct.π (fun i : Fin (Nat.card G) ↦ (L.power (-(i.val : ℤ))).moduleSheaf) i).val.app
        (Opposite.op U) u = frameExpansionOn hπ v hv hover hχ hs ht ha ha₁ ham hinj U u i :=
  frameDirectImageIso_hom_π_app hπ v hv hover hχ hs ht ha ha₁ ham hinj U u i

end FrameExpansion

section RootCohomology

open LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  [T2Space M] [FiniteDimensional ℂ E] [CompactSpace M]

example (q : ℕ) :
    Nonempty ((trivial E (L.Root s hn hs)).cohomology q ≃ₗ[ℂ]
      ((i : Fin n) → (L.power (-(i.val : ℤ))).cohomology q)) :=
  ⟨Root.cohomologyEquiv q⟩

example (q : ℕ) :
    finrank ℂ ((trivial E (L.Root s hn hs)).cohomology q) =
      ∑ i : Fin n, finrank ℂ ((L.power (-(i.val : ℤ))).cohomology q) :=
  Root.finrank_cohomology q

example :
    structureEulerChar E (L.Root s hn hs) =
      ∑ i : Fin n, (L.power (-(i.val : ℤ))).holomorphicEulerChar :=
  Root.structureEulerChar_eq_sum

example (hL : L.firstChern = 0) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E M :=
  Root.structureEulerChar_eq_mul hL

example (s₂ : (L.power (2 : ℕ)).sections) (hs₂ : ∀ x, s₂.val x ≠ 0) :
    structureEulerChar E (L.Root s₂ (show 0 < 2 by decide) hs₂) =
      (L.power 0).holomorphicEulerChar + (L.power (-1)).holomorphicEulerChar := by
  rw [Root.structureEulerChar_eq_sum]
  simp [Fin.sum_univ_two]

end RootCohomology

section PeriodRestriction

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

example {I : Type} [Fintype I] (a : I → ℝ) {i : I} (hi : a i ≠ 0) :
    ∃ (f : ℝ →+ ℚ) (m : I → ℤ), m i ≠ 0 ∧ ∀ j, f (a j) = m j :=
  exists_additive_integral_values a hi

example {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {Z : Set X} (hz : IsCompact Z) {b : Hs (GX (TopCat.of X) ℝ) 1}
    (h : BaseMap.pullConstant (Trace.incl (X := TopCat.of X) Z) ℝ 1 b = 0) :
    ∃ U : Opens X, Z ⊆ (U : Set X) ∧
      BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (U : Set X)) ℝ 1 b = 0 :=
  DirectImage.exists_open_pullConstant_eq_zero hz h

example {A : Type} [AddCommGroup A] {f : A →+ ℤ} (hf : f ≠ 0) :
    ∃ (g : A →+ ℤ) (z : A) (d : ℤ), g z = 1 ∧ d ≠ 0 ∧ f = d • g :=
  exists_primitive_integer_multiple hf

example {X : Type} [TopologicalSpace X] {b : SingularCohomology X ℤ 1} (hb : b ≠ 0) :
    ∃ (a : SingularCohomology X ℤ 1) (z : FirstHomology X) (d : ℤ),
      Singular.cohomologyOneEquiv X ℤ a z = 1 ∧ d ≠ 0 ∧ b = d • a :=
  Singular.exists_primitive_multiple hb

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example {I : Type} [Fintype I] (u : I → Hs (GX (TopCat.of X) ℤ) 1) (a : I → ℝ) :
    constantHolomorphicClass E X Complex.ofRealHom.toAddMonoidHom 1 (realPeriodCombination u a) =
      ∑ i, (a i : ℂ) • integralHolomorphicClass E X 1 (u i) :=
  constantHolomorphicClass_realPeriodCombination u a E _

variable {F : LineCocycle E X X} {s : F.sections}

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (LineCocycle.divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) :
    ∃ (b : Hs (GX (TopCat.of X) ℤ) 1) (U : Opens X),
      integralHolomorphicClass E X 1 b ≠ 0 ∧ {x | s.val x = 0} ⊆ (U : Set X) ∧
      holomorphicCohomologyPullback (contMDiff_subtypeVal (U := U)) 1
        (integralHolomorphicClass E X 1 b) = 0 := by
  apply LineCocycle.exists_integralPeriod_zeroOn s hs hc
  rw [hd]
  exact lt_of_lt_of_le (by norm_num) hb

end PeriodRestriction

section CanonicalDivisorObstruction

open CategoryTheory TopologicalSpace LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections}

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) {n : ℕ} (hn : 0 < n) :
    ∃ (U : Opens X) (L : LineCocycle E X X), {x | s.val x = 0} ⊆ (U : Set X) ∧
      L.firstChern = 0 ∧ orderOf L.picardClass = n ∧ (L.restrict U).IsTrivial := by
  apply exists_torsion_trivialOn_divisor s hs hc _ hn
  rw [hd]
  exact lt_of_lt_of_le (by norm_num) hb

example (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hb : 3 ≤ firstBettiNumber X) :
    ∃ A : LineCocycle E X X, orderOf A.picardClass = 2 ∧
      Nonempty (divisorStructureModule s ≅ divisorModule s A) ∧
      1 ≤ finrank ℂ (A.cohomology 1) + finrank ℂ ((F.homLine A).cohomology 2) := by
  obtain ⟨A,_,ho,he,h⟩ := exists_torsion_divisor_inequality s hs hc
    (by rw [hd]; exact lt_of_lt_of_le (by norm_num) hb) (n := 2) (by decide)
  rw [hd] at h
  exact ⟨A,ho,he,h⟩

example (ha : algebraicDimension E X = 0) (ht : F.IsTorsion) (hn : ¬ F.IsTrivial)
    {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    Subsingleton (F.Hom (canonicalLine E X)) :=
  subsingleton_hom_of_torsion ha ht hn hu

example (h : ∀ q, 3 ≤ q → Subsingleton (F.cohomology q)) :
    F.holomorphicEulerChar = (finrank ℂ F.sections : ℤ) - finrank ℂ (F.cohomology 1) +
      finrank ℂ (F.cohomology 2) :=
  F.holomorphicEulerChar_three_terms h

example (h : ∀ q, 3 ≤ q → Subsingleton (holomorphicCohomology E X q)) :
    structureEulerChar E X = 1 - (finrank ℂ (holomorphicCohomology E X 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E X 2) :=
  structureEulerChar_three_terms h

example (ha : algebraicDimension E X = 0) (hb : 3 ≤ firstBettiNumber X)
    (hs : s ≠ 0) (hc : IsPreconnected {x | s.val x = 0})
    (hd : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
    (hχ : 0 ≤ structureEulerChar E X) {u : (canonicalLine E X).sections} (hu : u ≠ 0) :
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) :=
  exists_higher_obstruction ha hb hs hc hd hχ hu

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections) :
    (canonicalLine E X).IsTrivial ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ A : LineCocycle E X X, A.firstChern = 0 ∧ orderOf A.picardClass = 2 ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (A.cohomology q) :=
  hm.canonical_trivial_or_higher_obstruction ha hb hχ hg

end CanonicalDivisorObstruction

section RealPeriodComparison

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

example {V : Type} [AddCommGroup V] [Module ℝ V] (S : Submodule ℝ V)
    [FiniteDimensional ℝ (V ⧸ S)] :
    finrank ℝ (V ⧸ S) ≤ 1 ↔
    ∀ x y : V, ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a • x + b • y ∈ S :=
  ⟨exists_mem_combination_of_finrank_quotient_le_one S,finrank_quotient_le_one_of_mem_combination S⟩

example (G : Type) [AddCommGroup G] [Module.Finite ℤ G] :
    ∃ z : Fin (finrank ℤ G) → (G →+ ℤ), ∀ f : G →+ ℝ,
      ∃ c : Fin (finrank ℤ G) → (ℤ →ₗ[ℤ] ℝ), ∀ x, f x = ∑ i, c i (z i x) :=
  exists_integral_character_system G ℝ

example (X : Type) [TopologicalSpace X] [Module.Finite ℤ (IntegralHomology X 1)] :
    ∃ u : Fin (finrank ℤ (IntegralHomology X 1)) → SingularCohomology X ℤ 1,
      ∀ v : SingularCohomology X ℝ 1,
      ∃ c : Fin (finrank ℤ (IntegralHomology X 1)) → (ℤ →ₗ[ℤ] ℝ),
        v = ∑ i, ANNS.Integral.SimplicialCochains.ordinaryCoefficientMap
          (simplices X) (c i) 1 (u i) :=
  Singular.exists_integral_spanning_classes X ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

example (q : ℕ) (x : Hs (GX (TopCat.of X) ℤ) q) :
    integralHolomorphicClass E X q x ∈ realPeriodImage E X q :=
  integralHolomorphicClass_mem_realPeriodImage E X q x

example [T2Space X] [ParacompactSpace X] (y : holomorphicCohomology E X 1) :
    y ∈ realPeriodImage E X 1 ↔
      ∃ v, singularToHolomorphic E X Complex.ofRealHom.toAddMonoidHom 1 v = y :=
  mem_realPeriodImage_iff_singular E X y

variable [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]

example :
    (finrank ℝ (realPeriodImage E X 1) : ℕ∞) = firstBettiNumber X :=
  finrank_realPeriodImage_one E X

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) = 1 := by
  have h := firstBettiNumber_add_realPeriodCodimension E X
  rw [hb,hq] at h
  have h' : 3 + finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) = 2 * 2 := by exact_mod_cast h
  omega

end RealPeriodComparison

section ImaginaryCechCriterion

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : X → Opens X}

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hr : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im = 0) :
    holomorphicCechClass hu hz ∈ realPeriodImage E X 1 :=
  mem_realPeriodImage_of_im_eq_zero hu hz hr

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (g : ∀ i, HolomorphicFunction E (U i))
    (h : ∀ (W : Opens X) (i j : X) (hi : W ≤ U i) (hj : W ≤ U j) (v : W),
      (holomorphicEdge z i j hi hj v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) :
    holomorphicCechClass hu hz ∈ realPeriodImage E X 1 :=
  mem_realPeriodImage_of_imaginary_coboundary hu hz g h

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) {V : X → Opens X} (hv : iSup V = ⊤)
    (r : Refinement (X := TopCat.of X) U V) :
    holomorphicCechClass hv (pull_holomorphicCochain_closed r hz) =
      holomorphicCechClass hu hz :=
  holomorphicCechClass_pull r hu hv hz

example (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    holomorphicCechClass hu (scaleHolomorphicCochain_add_closed 1 (-1) hz hw) =
      holomorphicCechClass hu hz - holomorphicCechClass hu hw := by
  rw [holomorphicCechClass_combination hu 1 (-1) hz hw]
  simp [sub_eq_add_neg]

example (hu : iSup U = ⊤) {z w : A (holomorphicAdditiveSheaf E X) U 1}
    (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0)
    (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0) :
    HasImaginaryPrimitiveCombination z w ↔
      ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
        a • holomorphicCechClass hu hz + b • holomorphicCechClass hu hw ∈ realPeriodImage E X 1 :=
  hasImaginaryPrimitiveCombination_iff hu hz hw

example (hu : iSup U = ⊤)
    {z : A (holomorphicAdditiveSheaf E X) U 1} (hz : d (holomorphicAdditiveSheaf E X) U 1 z = 0) :
    HasImaginaryPrimitiveCombination z z := by
  apply (hasImaginaryPrimitiveCombination_iff hu hz hz).mpr
  exact ⟨1,-1,Or.inl one_ne_zero,by simp⟩

example (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) :
    finrank ℝ (holomorphicCohomology E X 1 ⧸ realPeriodImage E X 1) ≤ 1 :=
  realPeriodCodimension_le_one_of_imaginary_primitives h

variable [FiniteDimensional ℂ E] [CompactSpace X] [T2Space X] [PreconnectedSpace X]

example :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 ↔
    ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w :=
  twice_irregularity_le_iff_imaginary_primitives E X

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : ∀ U : X → Opens X, iSup U = ⊤ →
      ∀ z w : A (holomorphicAdditiveSheaf E X) U 1,
        d (holomorphicAdditiveSheaf E X) U 1 z = 0 →
        d (holomorphicAdditiveSheaf E X) U 1 w = 0 → HasImaginaryPrimitiveCombination z w) : 3 ≤ firstBettiNumber X := by
  have hh := twice_irregularity_le_of_imaginary_primitives h
  rw [hq] at hh
  by_contra! ht
  have hu : firstBettiNumber X + 1 ≤ 3 := Order.add_one_le_of_lt ht
  exact (by norm_num : ¬ (((2 * 2 : ℕ) : ℕ∞) ≤ 3)) (hh.trans hu)

end ImaginaryCechCriterion

section BettiPeriodBounds

open Function

example {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (v : Fin 5 → V) (hv : finrank ℂ V ≤ 3) :
    ∃ w : Fin 2 → Fin 5 → ℂ, LinearIndependent ℂ w ∧ ∀ j, (∑ i, w j i • v i) = 0 :=
  exists_independent_relations v (by simp; omega)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example :
    firstBettiNumber X ≤ ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_le_twice_irregularity E X

example (hb : 0 < firstBettiNumber X) :
    0 < finrank ℂ (holomorphicCohomology E X 1) :=
  irregularity_pos_of_firstBettiNumber_pos E hb

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 3 ≤ firstBettiNumber X) :
    ∃ α : holomorphicOneForms E X, α ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_independent_oneForms_of_firstBettiNumber_ge
    (E := E) (X := X) (n := 1) (by rw [hq]; norm_num; exact hb)
  exact ⟨v 0,hv.ne_zero 0⟩

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 3) (hb : 5 ≤ firstBettiNumber X) :
    ∃ α : Fin 2 → holomorphicOneForms E X, LinearIndependent ℂ α :=
  exists_independent_oneForms_of_firstBettiNumber_ge (by rw [hq]; norm_num; exact hb)

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0) :
    firstBettiNumber X ≤ ((finrank ℂ (holomorphicCohomology E X 1) + 2 : ℕ) : ℕ∞) := by
  let : FiniteDimensional ℂ (holomorphicOneForms E X) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d
  apply (firstBettiNumber_le_irregularity_add_oneForms E X).trans
  exact_mod_cast Nat.add_le_add_left (finrank_holomorphicOneForms_le_two ha d) _

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) ≤ 3 := by
  let : FiniteDimensional ℂ (holomorphicOneForms E X) :=
    finiteDimensional_holomorphicOneForms_of_algebraicDimension_zero ha d
  have h := finrank_holomorphicOneForms_le_two ha d
  have h' := irregularity_le_oneForms_add_one hb
  omega

example (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    finrank ℂ (holomorphicCohomology E X 1) = 0 ↔ firstBettiNumber X = 0 :=
  irregularity_zero_iff_of_betti_bound hb

example (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    firstBettiNumber X = 3 ∨ firstBettiNumber X = 4 :=
  firstBettiNumber_three_or_four_of_irregularity_two hb hq

end BettiPeriodBounds

section TripleEulerTest

open Function

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [T2Space X] [CompactSpace X]

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : 0 < firstBettiNumber X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ IsCyclic (deck p) ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ algebraicDimension E Y = 0 ∧
      structureEulerChar E Y = 3 * structureEulerChar E X := by
  obtain ⟨Y,t,c,m,k,p,hY,hp,_,_,hn,hc,haY,_,_,he⟩ :=
    exists_euler_cover_of_algebraicDimension_zero d ha hb (n := 3) (by decide)
  exact ⟨Y,t,c,m,k,p,hY,hp,hc,hn,haY,by simpa using he⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) ≤ finrank ℂ (canonicalLine E X).sections)
    (hr : finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicOneForms E X) + 1) :
    -2 ≤ structureEulerChar E X ∧ structureEulerChar E X ≤ 2 :=
  structureEulerChar_bounds_of_algebraicDimension_zero d ha hv ht hr

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (he : 3 ≤ |structureEulerChar E X|) :
    (∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E X i)) ∨
    finrank ℂ (canonicalLine E X).sections < finrank ℂ (holomorphicCohomology E X 2) ∨
    finrank ℂ (holomorphicOneForms E X) + 1 < finrank ℂ (holomorphicCohomology E X 1) :=
  cohomology_obstruction_of_large_structureEulerChar d ha he

example (ha : algebraicDimension E X = 0) (he : structureEulerChar E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      finrank ℂ (canonicalLine E X).sections = 0) ∨
    ((firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
      finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1) :=
  betti_cases_of_structureEulerChar_eq_zero ha he hv ht hb

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (ht : finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤
      firstBettiNumber X + 1) :
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections ≤ 1 ∧
      structureEulerChar E X = 1 + (finrank ℂ (canonicalLine E X).sections : ℤ)) ∨
    (structureEulerChar E X = 0 ∧
      (firstBettiNumber X = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
        finrank ℂ (canonicalLine E X).sections = 0 ∨
       (firstBettiNumber X = 3 ∨ firstBettiNumber X = 4) ∧
        finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ finrank ℂ (canonicalLine E X).sections = 1)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 3) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      finrank ℂ (holomorphicCohomology E X 1) ≤ finrank ℂ (holomorphicCohomology E Y 1) ∧
      structureEulerChar E Y = 3 * structureEulerChar E X ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (canonicalLine E Y).sections < finrank ℂ (holomorphicCohomology E Y 2) ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞)) :=
  betti_cases_or_triple_cover_obstruction d ha hv ht hb

end TripleEulerTest

section AlternatingPeriodComparison

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology Module
open ANNS.ChapterII Singular HolomorphicModule Function
open scoped ComplexConjugate

example (x y : ℂ) :
    (squareDifference x y).im = ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 :=
  squareDifference_im x y

example :
    (squareDifference 0 1 + squareDifference 1 (1 + Complex.I) -
      squareDifference 0 (1 + Complex.I)).re = 1 := by
  rw [squareDifference_triple]
  simp

example :
    (squareDifference 0 Complex.I + squareDifference Complex.I (1 + Complex.I) -
      squareDifference 0 (1 + Complex.I)).re = -1 := by
  rw [squareDifference_triple]
  simp

example {V : Type} [AddCommGroup V] [Module ℂ V]
    {v : Fin 3 → V} (hv : LinearIndependent ℝ v)
    {u : Fin 3 → ℂ} (hn : u ≠ 0) (hu : (∑ i, u i • v i) = 0) :
    ∃ i j, (u j * conj (u i)).im ≠ 0 :=
  exists_nonzero_area_of_relation hv hn hu

example (φ : (Fin 3 → ℤ) →+ ℂ)
    {i j : Fin 3} (hij : (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0)
    {a : ℝ} (ha : a ≠ 0) :
    ∃ (l : ℝ →+ ℚ) (x y : (Fin 3 → ℤ) →+ ℚ),
      x (Pi.single i 1) = 0 ∧ y (Pi.single i 1) ≠ 0 ∧
      x (Pi.single j 1) ≠ 0 ∧ y (Pi.single j 1) = 0 ∧
      ∀ v w, x v * y w - x w * y v = l (a * (φ w * conj (φ v)).im) :=
  exists_rational_period_area φ hij ha

example {Y : TopCat.{0}} {ι : Type} {U : ι → Opens Y}
    {x y c : A (GX Y ℚ) U 1} (hx : d (GX Y ℚ) U 1 x = 0) (hy : d (GX Y ℚ) U 1 y = 0)
    (h : ∀ (i j k : ι) (p : Y), p ∈ U i → p ∈ U j → p ∈ U k →
      Transition.value c i j p + Transition.value c j k p - Transition.value c i k p =
        Transition.value x i j p * Transition.value y j k p -
          Transition.value x j k p * Transition.value y i j p) :
    ∃ u, IsTwistedLift x y u :=
  exists_twistedLift_of_alternating_difference hx hy h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (_ : ∀ i, i ∈ U i) (hu : iSup U = ⊤)
      (w : A (holomorphicAdditiveSheaf E X) U 1) (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0),
      holomorphicCechClass hu hw ∉ realPeriodImage E X 1 :=
  exists_nonreal_holomorphicCechClass_of_three hb hq

example {U : X → Opens X} (hu : iSup U = ⊤)
    {w : A (holomorphicAdditiveSheaf E X) U 1} (hw : d (holomorphicAdditiveSheaf E X) U 1 w = 0)
    (hn : holomorphicCechClass hu hw ∉ realPeriodImage E X 1)
    (b : ℝ) (V : X → Opens X) (hv : iSup V = ⊤)
    (r : X → X) (hr : ∀ i, V i ≤ U (r i)) (g : ∀ i, HolomorphicFunction E (V i))
    (hg : ∀ (W : Opens X) (i j : X) (hi : W ≤ V i) (hj : W ≤ V j) (v : W),
      ((b : ℂ) * holomorphicEdge w (r i) (r j) (hi.trans (hr i)) (hj.trans (hr j)) v).im =
        (g j ⟨v.val,hj v.property⟩ - g i ⟨v.val,hi v.property⟩).im) : b = 0 :=
  eq_zero_of_imaginary_primitive_of_nonreal hu hw hn b V hv r hr g hg

example (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (u : Fin 3 → Hs (GX (TopCat.of X) ℤ) 1) (φ : (Fin 3 → ℤ) →+ ℂ),
      LinearIndependent ℝ (fun i ↦ integralHolomorphicClass E X 1 (u i)) ∧
      constantHolomorphicClass E X φ 1 (integralTupleClass u) = 0 ∧
      ∃ i j, (φ (Pi.single j 1) * conj (φ (Pi.single i 1))).im ≠ 0 :=
  exists_three_periods_nonzero_area hb.ge (by omega)

example (h : HasSquareImaginaryComparison E X) (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) :
    ∃ (U : X → Opens X) (hu : iSup U = ⊤) (x y : A (GX (TopCat.of X) ℚ) U 1)
      (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0),
      LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] ∧
      ∃ c, IsTwistedLift x y c :=
  h.exists_independent_lift hb hq

example (ha : algebraicDimension E X = 0) {U : X → Opens X}
    (hu : iSup U = ⊤) {x y : A (GX (TopCat.of X) ℚ) U 1}
    (hx : d (GX (TopCat.of X) ℚ) U 1 x = 0) (hy : d (GX (TopCat.of X) ℚ) U 1 y = 0)
    (h : LinearIndependent ℝ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy]) :
    LinearIndependent ℂ ![rationalCechClass E hu x hx,rationalCechClass E hu y hy] :=
  linearIndependent_complex_rationalCechClass ha hu hx hy h

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X) :
    ∃ T : RationalExtension X X, rationalCechClass E T.cover T.cocycle T.closed ≠ 0 ∧
      Surjective (moduleCohomologyMap 1 (T.projection E)) :=
  exists_extension_of_square_comparison ha hb hq h

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X)
    (hz : Subsingleton (holomorphicCohomology E X 3)) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 * finrank ℂ (holomorphicCohomology E X 2) :=
  exists_rank_two_of_square_comparison ha hb hq h hz

example (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 3) (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (h : HasSquareImaginaryComparison E X)
    (hz : Subsingleton (holomorphicCohomology E X 3))
    (hp : finrank ℂ (holomorphicCohomology E X 2) = 1) :
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 := by
  simpa only [hp,mul_one] using exists_rank_two_of_square_comparison ha hb hq h hz

end AlternatingPeriodComparison

section SurfaceComparisonCases

open Function CategoryTheory TopologicalSpace LineCocycle HolomorphicModule

example {X Y Z : Type} {p : Y → X} {q : Z → Y} {x : X}
    (hp : Nat.card {y // p y = x} = 2)
    (hq : ∀ y, p y = x → Nat.card {z // q z = y} = 3) :
    Nat.card {z // (p ∘ q) z = x} = 6 :=
  card_fiber_comp_of_positive (by decide : 0 < 2) (by decide : 0 < 3) hp hq

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
  (hm : IsMinimalSurface E X)

example {ι : Type} {L : LineCocycle E X ι} (s : (L.power (5 : ℕ)).sections)
    (hs : ∀ x, s.val x ≠ 0) (q : ℕ) :
    ∃ j : (L.power (-8)).cohomology q →ₗ[ℂ]
        holomorphicCohomology E (L.Root s (by decide : 0 < 5) hs) q, Injective j := by
  obtain ⟨j,p,h⟩ := Root.exists_cohomology_retraction s (by decide : 0 < 5) hs (-8) q
  exact ⟨j,h.injective⟩

example {L : LineCocycle E X X} (hL : L.firstChern = 0) (ho : orderOf L.picardClass = 2)
    (h : Nontrivial (L.cohomology 3)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q) :=
  exists_double_cover_of_high_cohomology d ha hL ho (by decide : 3 ≤ 3) h

example (ho : canonicalOrder E X = 1) (he : structureEulerChar E X = 0)
    (hn : ¬ IsComplexTorus E X)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i))
    (h₂ : finrank ℂ (holomorphicCohomology E X 2) = 1)
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1)
    (hs : HasSquareImaginaryComparison E X) :
    firstBettiNumber X = 3 ∧
    ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
      (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
      (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
      (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
      finrank ℂ (moduleCohomology N 2) = 2 := by
  rcases rank_two_obstruction_of_trivial_canonical d ha ho he hn with
    ⟨i,hi,h⟩|h|h|⟨h,_,hr⟩
  · exact (not_nontrivial_iff_subsingleton.mpr (hv i hi) h).elim
  · exact (h h₂).elim
  · exact (not_lt_of_ge hb h).elim
  · exact ⟨h,hr.resolve_left (not_not.mpr hs)⟩

example (ht : 0 < canonicalOrder E X) (hb : 0 < firstBettiNumber X)
    (hn : ¬ IsComplexTorus E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsMinimalSurface E Y ∧
      IsCoveringMap p ∧ Surjective p ∧ IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      ((∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X) ∨
       (∀ x, Nat.card {y : Y // p y = x} = canonicalOrder E X * 3)) ∧
      algebraicDimension E Y = 0 ∧ canonicalOrder E Y = 1 ∧
      firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ 1 ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (firstBettiNumber Y = 3 ∧ finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
         (¬ HasSquareImaginaryComparison E Y ∨
          ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           finrank ℂ (moduleCohomology N 2) = 2))) :=
  exists_cover_of_torsion_not_torus d ha hb ht hn

example (hk : kodairaDimension E X ≠ ⊥)
    (hg : finrank ℂ (canonicalLine E X).sections + finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
    (ht : ¬ (canonicalLine E X).IsTorsion) :
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) :=
  (hm.torsion_or_adjoint_obstruction ha hk hg).resolve_left ht

example (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hg : finrank ℂ (canonicalLine E X).sections = 1)
    (hn : ¬ IsK3Surface E X) :
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) :=
  (hm.k3_or_adjoint_obstruction ha hq hg).resolve_left hn

example (hb : firstBettiNumber X = 1)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hg : finrank ℂ (canonicalLine E X).sections = 0)
    (h : canonicalOrder E X = 0) :
    IsClassVII E X ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      D.IsNumericallyConnected hm.dimension ∧ F.intersectionNumber hm.dimension F = 0 ∧
      0 < finrank ℂ (((canonicalLine E X).tensor F).cohomology 2) ∧
      Subsingleton (((canonicalLine E X).tensor F).Hom (canonicalLine E X))) := by
  rcases hm.classVII_or_cover_obstruction ha hb hq hg with h|⟨ho,_⟩|h
  · exact .inl h
  · omega
  · exact .inr h

example (hb : 3 ≤ firstBettiNumber X) (hχ : 0 ≤ structureEulerChar E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2)
    (hg : 0 < finrank ℂ (canonicalLine E X).sections)
    (hv : ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) :
    IsComplexTorus E X ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    (∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧
      (∀ x, Nat.card {y : Y // p y = x} = 2) ∧ IsCyclic (deck p) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      structureEulerChar E Y = 2 * structureEulerChar E X ∧
      ∃ q, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E Y q)) ∨
    (canonicalOrder E X = 1 ∧ firstBettiNumber X = 3 ∧
     (¬ HasSquareImaginaryComparison E X ∨
      ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
        (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X)),
        (∀ p : X, ∃ (V : Opens X) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
        (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E X), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
        2 ≤ finrank ℂ (moduleCohomology N 2))) :=
  hm.torus_or_comparison_obstruction ha hb hχ hq hg hv

example :
    (IsClassVII E X ∨ IsK3Surface E X ∨ IsComplexTorus E X) ∨
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      finrank ℂ (canonicalLine E X).sections = 0 ∧ finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      finrank ℂ ((canonicalLine E X).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E X i)) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E X).cohomology 1) ∨
    finrank ℂ ((canonicalLine E X).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E X μ), Subsingleton (B.Hom (canonicalLine E X)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → X) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E X ∨ n = canonicalOrder E X * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ finrank ℂ (moduleCohomology N 2)))) :=
  hm.algebraicDimension_zero_alternatives ha

end SurfaceComparisonCases

section BlowdownComparison

open CategoryTheory TopologicalSpace HolomorphicModule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X Y : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  {n : ℕ} {p : X → Y} {ι : Type*}

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Y) (L : LineCocycle E Y ι) :
    IsIso (L.pullbackUnit φ.contMDiff) :=
  L.isIso_pullbackUnit_of_equiv φ

example (h : IsBlowdownSequence E n p) (L : LineCocycle E Y ι) :
    ∃ e : ∀ q : ℕ, L.cohomology q ≃ₗ[ℂ] (L.pullback h.holomorphic).cohomology q,
      ∀ x : L.cohomology 0,
        (L.pullback h.holomorphic).cohomologyZero (e 0 x) = L.pullbackSections h.holomorphic (L.cohomologyZero x) :=
  h.exists_cohomologyEquiv L

example (h : IsBlowdownSequence E n p) (L : LineCocycle E Y ι) :
    (L.pullback h.holomorphic).holomorphicEulerChar = L.holomorphicEulerChar :=
  h.holomorphicEulerChar_eq L

example (M : MinimalModel E X) :
    finrank ℂ (holomorphicCohomology E X 1) = finrank ℂ (holomorphicCohomology E M.Space 1) :=
  M.finrank_holomorphicCohomology_eq 1

example (M : MinimalModel E X) : structureEulerChar E X = structureEulerChar E M.Space :=
  M.structureEulerChar_eq

end BlowdownComparison

section ComparisonOnModels

open Function CategoryTheory TopologicalSpace HolomorphicModule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0) :
    ((IsClassVII E M.Space ∧ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1) ∨
      (kodairaDimension E X = 0 ∧ canonicalOrder E M.Space = 1 ∧
        ((IsK3Surface E M.Space ∧ firstBettiNumber X = 0) ∨
         (IsComplexTorus E M.Space ∧ firstBettiNumber X = 4)))) ∨
    (firstBettiNumber X = 0 ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧
      plurigenus E X 1 = 0 ∧ finrank ℂ (holomorphicCohomology E X 2) = 0 ∧
      finrank ℂ ((canonicalLine E M.Space).cohomology 1) = 0 ∧ structureEulerChar E X = 1 ∧
      ∀ i, 3 ≤ i → Subsingleton (holomorphicCohomology E M.Space i)) ∨
    finrank ℂ (holomorphicCohomology E X 1) < finrank ℂ ((canonicalLine E M.Space).cohomology 1) ∨
    finrank ℂ ((canonicalLine E M.Space).cohomology 2) = 0 ∨
    (∃ (μ : Type) (B : LineCocycle E M.Space μ), Subsingleton (B.Hom (canonicalLine E M.Space)) ∧
      0 < finrank ℂ (B.cohomology 2)) ∨
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (_ : ConnectedSpace Y) (p : Y → M.Space) (n : ℕ),
      IsCompactComplexSurface E Y ∧ IsCoveringMap p ∧ Surjective p ∧
      IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p ∧ (∀ x, Nat.card {y : Y // p y = x} = n) ∧
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = canonicalOrder E M.Space ∨ n = canonicalOrder E M.Space * 3) ∧
      algebraicDimension E Y = 0 ∧ firstBettiNumber X ≤ firstBettiNumber Y ∧
      ((∃ i, 3 ≤ i ∧ Nontrivial (holomorphicCohomology E Y i)) ∨
       finrank ℂ (holomorphicCohomology E Y 2) ≠ finrank ℂ (canonicalLine E Y).sections ∨
       firstBettiNumber Y + 1 < ((2 * finrank ℂ (holomorphicCohomology E Y 1) : ℕ) : ℕ∞) ∨
       (canonicalOrder E Y = 1 ∧ firstBettiNumber Y = 3 ∧
        finrank ℂ (holomorphicCohomology E Y 1) = 2 ∧
        (¬ HasSquareImaginaryComparison E Y ∨
         ∃ (N : SheafOfModules.{0} (holomorphicStructureSheaf E Y))
           (π : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y)),
           (∀ p : Y, ∃ (V : Opens Y) (_ : p ∈ V) (s : Fin 2 → onOpen N V), IsFreeTuple s) ∧
           (∀ f : N ⟶ SheafOfModules.unit (holomorphicStructureSheaf E Y), ∃ c : ℂ, f = π ≫ scalarEnd _ c) ∧
           2 ≤ finrank ℂ (moduleCohomology N 2)))) :=
  M.algebraicDimension_zero_alternatives ha

end ComparisonOnModels

section RealSurfacePairing

open CategoryTheory Singular

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

example (a : ULift.{0} ℤ) : realCoefficient (-1) a = -(a.down : ℝ) := by
  rw [realCoefficient_apply, mul_neg_one]

example (X : Type) [TopologicalSpace X] (n : ℕ) :
    Function.Injective ((TopCat.of X).singularKronecker (R := integerCoefficients.{0})
      (M := ModuleCat.of ℤ ℝ) ℤ n) :=
  injective_singularKronecker_divisible X ℝ n

example (X : Type) [TopologicalSpace X] (n : ℕ) [Module.Finite ℤ (IntegralHomology X n)]
    (hz : finrank ℤ (IntegralHomology X n) = 0)
    (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) n) : a = 0 := by
  obtain ⟨v,hv⟩ := exists_integral_span_real_values X n
  obtain ⟨x,hx⟩ := hv a
  let : IsEmpty (Fin (finrank ℤ (IntegralHomology X n))) := by rw [hz]; infer_instance
  simpa using hx

example (X : Type) [TopologicalSpace X] (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 1)
    (r s : ℝ) :
    (TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv realMultiplication
      1 1 2 rfl (toRealValues X 1 r a) (toRealValues X 1 s b) =
      toRealValues X 2 (r * s)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          (ModuleCat.uliftTensorSelfIso ℤ).hom 1 1 2 rfl a b) :=
  cup_toRealValues X 1 1 2 rfl a b r s

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]

variable (d : finrank ℂ E = 2)


example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b =
      (complexFundamentalOrientation X (r := 1) d).evalFundamentalClass
        (real_dimension_of_complex (r := 1) d) (ModuleCat.of ℤ ℝ) (ContinuousMap.id X)
        ((TopCat.of X).singularCup ℤ (ModuleCat.uliftTensorSelfIso ℤ).inv
          realMultiplication 2 2 4 rfl a b) :=
  surfaceRealIntersectionForm_apply d a b

example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2) (r s : ℝ) :
    surfaceRealIntersectionForm X d (toRealValues X 2 r a) (toRealValues X 2 s b) =
      r * s * (surfaceIntersectionForm X d a b : ℝ) :=
  realIntersectionForm_toRealValues (complexFundamentalOrientation X (r := 1) d)
    (real_dimension_of_complex (r := 1) d) a b r s

example (a b : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2) :
    surfaceRealIntersectionForm X d a b = surfaceRealIntersectionForm X d b a :=
  surfaceRealIntersectionForm_comm d a b

example (a : (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ (ModuleCat.of ℤ ℝ) 2)
    (ha : 0 < surfaceRealIntersectionForm X d a a) :
    ∃ (v : Fin (finrank ℤ (IntegralHomology X 2)) → (TopCat.of X).singularCohomology integerCoefficients.{0} ℤ integerCoefficients.{0} 2)
      (x : Fin (finrank ℤ (IntegralHomology X 2)) → ℝ),
      0 < ∑ i, ∑ j, x i * x j * (surfaceIntersectionForm X d (v i) (v j) : ℝ) := by
  obtain ⟨v,hv⟩ := exists_surfaceRealIntersectionForm_expansion X d
  obtain ⟨x,_,hx⟩ := hv a
  exact ⟨v,x,hx ▸ ha⟩

end RealSurfacePairing

section
open Filter Radial Metric
open scoped ENat Topology

example {ι : Type*} [Fintype ι] {f : (ι → ℂ) → ℂ}
    (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    jet (f + f) n = jet f n + jet f n :=
  jet_add hf hf n

example {f : (Fin 2 → ℂ) → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 2))
    (hb : ∀ z ∈ closedBall 0 2, ‖f z‖ ≤ 1)
    (hz : ∀ k < 3, jet f k = 0) {v : Fin 2 → ℂ} (hv : v ∈ closedBall 0 1) :
    8 * ‖f v‖ ≤ 1 := by
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
  exact norm_le_of_jet_eq_zero (r := 1) (n := 3) (B := 1) (by norm_num)
    (by simpa using hf) (by simpa using hb) hz hv

example {ι : Type*} {f g : (ι → ℂ) → ℂ} {m : MonomialOrder ι} {a b : ι →₀ ℕ}
    (hf : HasInitial m f a) (hg : HasInitial m g b) :
    HasInitial m (f ^ 2 * g) (2 • a + b) :=
  (hf.pow 2).mul hg

example {S : Set (Fin 2 →₀ ℕ)} {N : ℕ} (hb : ∀ a ∈ S, ∀ i, a i ≤ N)
    (hd : ∀ a ∈ S, ∀ (n : ℕ) (b : Fin n → Fin 2 →₀ ℕ), (∀ j, b j ∈ S) →
      LinearIndependent ℚ (fun j ↦ exponentVector (b j) - exponentVector a) → n ≤ 1) :
    Nat.card S ≤ N + 1 := by simpa using card_exponents_le hb hd

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

example {α : Type*} (S : IsCompactComplexSurface E M) (L : LineCocycle E M α) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) ^ 2 := by
  have : FiniteDimensional ℂ E := .of_finrank_pos (by rw [S.dimension]; decide)
  have := S.hausdorff
  have := S.compact
  simpa only [S.dimension] using L.exists_finrank_power_bound

example (S : IsCompactComplexSurface E M) {a χ : ℤ} (ha : 0 < a)
    (h : ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * a + 2 * χ ≤
      2 * (plurigenus E M m : ℤ)) :
    kodairaDimension E M = 2 :=
  S.kodairaDimension_eq_two_of_plurigenus_estimate ha h

example (S : IsCompactComplexSurface E M) (d : ℕ)
    (h : ∃ᶠ m : ℕ in atTop, m ^ 2 ≤ plurigenus E M (d * m)) :
    kodairaDimension E M = 2 := by
  apply S.kodairaDimension_eq_two_of_quadratic (a := 1) (b := 0) (c := 1) (d := d)
    (by norm_num)
  apply h.mono
  intro m hm
  have hm' : (m : ℤ) ^ 2 ≤ plurigenus E M (d * m) := by exact_mod_cast hm
  simp only [Nat.cast_one, one_mul, add_zero]
  nlinarith

variable [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M]

example (h : kodairaDimension E M ≤ 1) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) := by
  simpa using plurigenus_bound_of_kodairaDimension_le E M (k := 1) (by simpa using h)

example (k : ℕ) : kodairaDimension E M ≤ (k : WithBot ℕ∞) ↔
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, plurigenus E M m ≤ C * (m + 1) ^ k :=
  kodairaDimension_le_iff_plurigenus_bound E M k

example : kodairaDimension E M ≤ (finrank ℂ E : WithBot ℕ∞) :=
  kodairaDimension_le_finrank E M

end

section
open scoped ENat

example {K A I : Type*} [Field K] [CommRing A] [Algebra K A] [Fintype I]
    {x : I → A} (h : AlgebraicIndependent K x) (r : I → ℕ) :
    AlgebraicIndependent K (fun i ↦ x i ^ (r i + 1)) :=
  algebraicIndependent_positive_powers h (fun _ ↦ Nat.succ_pos _)

example (k n : ℕ) :
    ∃ u : (Fin k → Fin (n + 1)) → Fin (k + 1) → ℕ,
      Function.Injective u ∧ ∀ w, ∑ i, u w i = k * n :=
  exists_homogeneous_box _ _ _ le_rfl

example {p q C : ℕ} (h : ∀ n : ℕ, (n + 1) ^ p ≤ C * (3 * n + 1) ^ q) : p ≤ q :=
  exponent_le_of_growth h

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [CompactSpace M] [T2Space M] [ConnectedSpace M]

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ s : Fin 3 → canonicalPower E M (d : ℤ),
      AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i)) :=
  exists_independent_canonicalTerms E M
    ((nat_le_kodairaDimension_iff_trdeg E M 2).mp (by simpa using h.ge))

example {d : ℕ} (s : Fin 3 → canonicalPower E M (d : ℤ))
    (h : AlgebraicIndependent ℂ (fun i ↦ canonicalTerm d (s i))) (n : ℕ) :
    (n + 1) ^ 2 ≤ plurigenus E M (d * (2 * n)) :=
  plurigenus_lower_of_independent_terms E M s h n _ le_rfl

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, (n + 1) ^ 2 ≤ plurigenus E M (d * n) :=
  exists_plurigenus_lower_multiples E M (by simpa using h.ge)

example (h : 0 ≤ kodairaDimension E M) :
    ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 1 ≤ plurigenus E M (d * n) := by
  simpa using exists_plurigenus_lower_multiples E M (k := 0) (by simpa using h)

example (h : ∀ n : ℕ, (n + 1) ^ 2 ≤ plurigenus E M (12 * n)) :
    2 ≤ kodairaDimension E M := by
  simpa using (nat_le_kodairaDimension_iff_lower_multiples E M 2).mpr
    ⟨12, by decide, h⟩

example (h : kodairaDimension E M = 1) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ m : ℕ,
      plurigenus E M m ≤ C * (m + 1) ∧
      (0 < plurigenus E M m → m + 1 ≤ B * plurigenus E M m) := by
  simpa using plurigenera_two_sided E M (k := 1) (by simpa using h)

end

section
open scoped ENat
open LineCocycle

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ M]

example (f : Fin 3 → meromorphicFunctions E M) :
    ∃ (A : LineCocycle E M (Fin 3 → M)) (t : A.sections) (ht : Dense {x | t.val x ≠ 0})
      (s : Fin 3 → A.sections), ∀ i, meromorphicQuotient (s i) t ht = f i :=
  exists_common_denominator f

example {ι : Type*} (A : LineCocycle E M ι) (t : A.sections)
    (ht : Dense {x | t.val x ≠ 0}) :
    Function.Injective (quotientLinear t ht) :=
  injective_quotientLinear t ht

variable [CompactSpace M] [T2Space M] [ConnectedSpace M]

example {f : Fin 2 → meromorphicFunctions E M} (h : AlgebraicIndependent ℂ f) :
    ∃ L : LineCocycle E M (Fin 2 → M), ∀ n D : ℕ, 2 * n ≤ D →
      (n + 1) ^ 2 ≤ finrank ℂ (L.power D).sections :=
  exists_power_lower_of_independent_functions h

example (h : algebraicDimension E M ≤ 1) {ι : Type*} (L : LineCocycle E M ι) :
    ∃ C : ℕ, 0 < C ∧ ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) := by
  simpa using L.exists_power_bound_of_algebraicDimension_le (k := 1) (by simpa using h)

example : kodairaDimension E M ≤ ((algebraicDimension E M).toENat : WithBot ℕ∞) :=
  kodairaDimension_le_algebraicDimension E M

example (h : kodairaDimension E M = 2) :
    ∃ d : ℕ, 0 < d ∧ ∃ (s : Fin 3 → canonicalPower E M (d : ℤ))
      (ht : Dense {x | (s 0).val x ≠ 0}), AlgebraicIndependent ℂ
        (fun i : Fin 2 ↦ meromorphicQuotient (L := (canonicalLine E M).power d)
          (s i.succ) (s 0) ht) :=
  (nat_le_kodairaDimension_iff_independent_ratios E M 2).mp (by simp [h])

example (S : IsCompactComplexSurface E M) (h : kodairaDimension E M = 2) :
    algebraicDimension E M = 2 :=
  S.algebraicDimension_eq_two_of_kodairaDimension h

example (S : IsCompactComplexSurface E M) (h : algebraicDimension E M = 2) :
    ∃ L : LineCocycle E M (Fin 2 → M), ∀ m : ℕ,
      (m + 1) ^ 2 ≤ 9 * finrank ℂ (L.power m).sections :=
  S.algebraicDimension_eq_two_iff_power_lower.mp h

example (S : IsCompactComplexSurface E M) {ι : Type*} (L : LineCocycle E M ι)
    (b : ℤ) (h : ∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) + b ≤
      2 * (finrank ℂ (L.power (3 * m : ℕ)).sections : ℤ)) :
    algebraicDimension E M = 2 := by
  apply S.algebraicDimension_eq_two_of_quadratic L (b := b) (a := 1) (c := 2) (d := 3)
    (by decide)
  apply Filter.Eventually.frequently
  filter_upwards [Filter.eventually_ge_atTop 2] with m hm
  simpa using h m hm

end

section
open LineCocycle

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {s t : L.sections}
variable [ConnectedSpace M] (d : finrank ℂ E = 2)

example (hs : Dense {x | s.val x ≠ 0}) (ht : ∀ x, s.val x = 0 → t.val x ≠ 0) :
    ∃ C : ℕ, ∀ m : ℕ, finrank ℂ (L.power m).sections ≤ C * (m + 1) :=
  finrank_power_bound_of_disjoint hs ht

example (D : IsCompactDivisor s) (Z : Set M) (hZ : Z.Finite)
    (h : ∀ x ∉ Z, ∃ v : L.sections, v.val x ≠ 0) :
    ∃ t : L.sections, (commonZeros s t).Finite :=
  D.exists_finite_commonZeros_of_generated d hZ h

example (ha : algebraicDimension E M = 2) :
    ∃ (A : LineCocycle E M (Fin 2 → M)) (s t : A.sections),
      Dense {x | s.val x ≠ 0} ∧ (commonZeros s t).Finite ∧ (commonZeros s t).Nonempty :=
  (algebraicDimension_eq_two_iff_pencil d).mp ha

example (hs : s ≠ 0) (hp : 0 < L.intersectionNumber d L) :
    algebraicDimension E M = 2 :=
  algebraicDimension_eq_two_of_effective d (L.dense_nonzero hs) hp

example (hs : s ≠ 0) (hp : 0 < L.intersectionNumber d L) (B : LineCocycle E M M) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ v : (B.tensor (L.power n)).sections, v ≠ 0 :=
  eventually_nonzero_twist d B (L.dense_nonzero hs) hp

example (ha : algebraicDimension E M = 2) :
    PicardGroup.riemannRochSubgroup (X := M) d = ⊤ :=
  riemannRochSubgroup_eq_top_of_algebraicDimension_two d ha

example (ha : algebraicDimension E M = 2) (m : ℤ) :
    2 * ((L.power m).holomorphicEulerChar - structureEulerChar E M) =
      m ^ 2 * L.intersectionNumber d L -
        m * (canonicalLine E M).intersectionNumber d L :=
  surfaceRiemannRoch_power_of_algebraicDimension_two d ha L m

example (ha : algebraicDimension E M = 2) :
    Subsingleton (L.cohomology 3) ↔ Subsingleton (holomorphicCohomology E M 3) :=
  subsingleton_higher_iff_of_algebraicDimension_two d ha L 3 le_rfl

example (ha : algebraicDimension E M = 2) (m : ℕ) :
    (m : ℤ) * (m - 1) * (canonicalLine E M).intersectionNumber d (canonicalLine E M) +
        2 * (1 - finrank ℂ (holomorphicCohomology E M 1) +
          finrank ℂ (holomorphicCohomology E M 2) : ℤ) ≤
      2 * ((plurigenus E M m : ℤ) + finrank ℂ (((canonicalLine E M).power m).cohomology 2)) :=
  plurigenus_estimate_with_second_cohomology d ha m

end

section
open LineCocycle
open scoped RiemannSphere

variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {L : LineCocycle E M ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {κ : Type*} {K : LineCocycle E M κ} {s : L.sections} {t : K.sections}
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hm : IsMinimalSurface E M)

example (h : L.IsNefOnCurves d) (ht : Dense {x | t.val x ≠ 0}) :
    0 ≤ L.intersectionNumber d K :=
  h.intersection_nonneg ht

example {u : L.sections} (hf : (commonZeros s u).Finite) : L.IsNefOnCurves d :=
  isNefOnCurves_of_pencil d hf

example (hk : kodairaDimension E M ≠ ⊥) (hs : s ≠ 0)
    (h : (canonicalLine E M).intersectionNumber d L < 0) :
    ∃ i : RiemannSphere → M, IsExceptionalCurveOfFirstKind E i ∧ Set.range i ∈ divisorComponents s :=
  exists_exceptional_component_of_negative_canonical d hk (L.dense_nonzero hs) h

example (hk : kodairaDimension E M ≠ ⊥) (hs : s ≠ 0) :
    0 ≤ (canonicalLine E M).intersectionNumber d L :=
  (hm.canonical_isNefOnCurves hk).intersection_nonneg (L.dense_nonzero hs)

example (h : L.IsNefOnCurves d) (g : K.IsNefOnCurves d) (ht : t ≠ 0)
    (he : DividesSection s t) : L.intersectionNumber d L ≤ K.intersectionNumber d K :=
  h.square_le_of_divides g (K.dense_nonzero ht) he

example (h : kodairaDimension E M ≠ ⊥) (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 :=
  kodairaDimension_eq_two_of_canonicalSquare_pos d h hp

example (h : kodairaDimension E M ≠ ⊥) :
    kodairaDimension E M = 2 ↔ 0 < canonicalSquare M d :=
  hm.kodairaDimension_eq_two_iff h

example (h : kodairaDimension E M = 1) : canonicalSquare M d = 0 :=
  hm.canonicalSquare_eq_zero_of_kodairaDimension_lt_two
    (kodairaDimension_nonneg_iff.mp (by simp [h])) (by simp [h])

example (h : kodairaDimension E M = 2) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ m : ℕ in Filter.atTop,
      (m + 1) ^ 2 ≤ B * plurigenus E M m ∧ plurigenus E M m ≤ C * (m + 1) ^ 2 :=
  eventually_quadratic_of_kodairaDimension_two d h

example (h : kodairaDimension E M = 2) (f : Fin 4 → meromorphicFunctions E M) :
    ∀ᶠ n : ℕ in Filter.atTop, ∃ (v : canonicalPower E M (n : ℤ)) (hv : Dense {x | v.val x ≠ 0})
      (u : Fin 4 → canonicalPower E M (n : ℤ)), ∀ i, meromorphicQuotient
        (L := (canonicalLine E M).power n) (u i) v hv = f i :=
  eventually_canonical_denominator_of_kodairaDimension_two d h f

end

section
open LineCocycle CurveDivisor
open scoped ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable (d : finrank ℂ E = 2) (hm : IsMinimalSurface E M) (P : MinimalModel E M)
  {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}

example (h : L.IsNefOnCurves d) (g : K.IsNefOnCurves d) {s : L.sections} {t : K.sections}
    (ht : t ≠ 0) (he : DividesSection s t) (hz : K.intersectionNumber d K = 0) :
    (L.homLine K).intersectionNumber d (L.homLine K) = 0 :=
  (h.fixed_part_intersections g (K.dense_nonzero ht) he hz).2.2

example (hK : (canonicalLine E M).IsNefOnCurves d)
    (hL : (canonicalLine E M).intersectionNumber d L = 0)
    (h : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hr : 1 < finrank ℂ L.sections) : IsEllipticSurface E M :=
  isEllipticSurface_of_isotropic_system d hK hL h hz hr

example (hz : canonicalSquare M d = 0) {m : ℕ} (hr : 1 < plurigenus E M m) :
    IsEllipticSurface E M :=
  hm.isEllipticSurface_of_plurigenus hz hr

example (hk : kodairaDimension E M = 1) : IsProperlyEllipticSurface E M :=
  (isProperlyEllipticSurface_iff (M := M) (E := E)).mpr
    ⟨⟨inferInstance,inferInstance,inferInstance,inferInstance,d⟩,hk⟩

example (hp : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ↔ canonicalSquare P.Space P.finrank = 0 :=
  P.isProperlyEllipticSurface_iff_zero hp

example (hn : kodairaDimension E M ≠ ⊥) :
    IsSurfaceOfGeneralType E M ↔ 0 < canonicalSquare P.Space P.finrank :=
  P.isSurfaceOfGeneralType_iff_pos hn

example (h : IsSurfaceOfGeneralType E M) : algebraicDimension E M = 2 :=
  h.algebraicDimension_eq_two

example (h : IsProperlyEllipticSurface E M) : ¬ IsSurfaceOfGeneralType E M :=
  h.not_generalType

example (h : IsCompactComplexSurface E M) (hk : 0 < kodairaDimension E M) :
    IsProperlyEllipticSurface E M ∨ IsSurfaceOfGeneralType E M :=
  h.classification_of_kodairaDimension_pos hk

example (hk : 0 < kodairaDimension E M) : ∀ᶠ m : ℕ in Filter.atTop, 0 < plurigenus E M m :=
  eventually_plurigenus_pos_of_kodairaDimension_pos d hk

example (k : ℕ) (hp : 0 < k) : kodairaDimension E M = (k : WithBot ℕ∞) ↔
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ m : ℕ in Filter.atTop,
      a * (m : ℝ) ^ k < plurigenus E M m ∧ (plurigenus E M m : ℝ) < b * (m : ℝ) ^ k :=
  kodairaDimension_eq_iff_strict_growth_of_surface d hp

example (h : IsEnriquesSurface E M) : kodairaDimension E M = 0 ∧ algebraicDimension E M ≠ 1 :=
  ⟨h.kodairaDimension_eq_zero,h.algebraicDimension_ne_one⟩

example (h : IsBiellipticSurface E M) : algebraicDimension E M = 2 ∧ kodairaDimension E M = 0 :=
  ⟨h.algebraicDimension_eq_two,h.kodairaDimension_eq_zero⟩

example (h : IsKodairaSurface E M) : 0 < algebraicDimension E M ∧ kodairaDimension E M = 0 :=
  ⟨h.algebraicDimension_pos,h.kodairaDimension_eq_zero⟩

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]

example {p : P.Space → B} (h : IsEllipticFibration E p) :
    IsEllipticFibration E (p ∘ P.projection) :=
  h.comp_blowdownSequence P.sequence

example {p : M → B} (h : IsEllipticFibration E p) (hr : IsRelativelyMinimal E p)
    (hp : 0 < ellipticDegree h.holomorphic h.surjective) :
    let Q := multipleFiberCorrection h.holomorphic h.surjective
    let l := 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E M
    let N := commonDenominator Q
    ∀ᶠ m : ℕ in Filter.atTop, (plurigenus E M (m + N) : ℤ) = plurigenus E M m + roundedDegree Q l N :=
  (h.eventually_plurigenus_of_pos hr hp).mono (fun _ h ↦ h.2.2)

end

section
open LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p) (b : B)
variable (d : finrank ℂ E = 2)
  {ι : Type} {A : LineCocycle E M ι} {s t : A.sections}
  {κ : Type*} {K : LineCocycle E M κ}

example (ht : t ≠ 0) (hf : (commonZeros t s).Finite) (ha : 0 < A.intersectionNumber d A)
    (n : ℕ) (hk : A.intersectionNumber d K < n) :
    finrank ℂ K.sections ≤ n * (n + finrank ℂ ((A.power (-1)).cohomology 1)) :=
  finrank_bound_of_intersection_lt d ht hf ha n K hk

example (ht : t ≠ 0) (hf : (commonZeros t s).Finite) (ha : 0 < A.intersectionNumber d A)
    (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections) :
    0 < A.intersectionNumber d K :=
  intersection_pos_of_unbounded_sections d ht hf ha hg

example (h : IsSurfaceOfGeneralType E M)
    (hn : K.IsNefOnCurves d) (hg : ∀ C : ℕ, ∃ n : ℕ, C < finrank ℂ (K.power n).sections) :
    0 < (canonicalLine E M).intersectionNumber d K :=
  hn.canonical_intersection_pos d hg h

example : ((line (point b)).pullback hp).IsNefOnCurves d :=
  isNefOnCurves_fiber hp hs b d

example (h : IsSurfaceOfGeneralType E M) :
    2 ≤ arithmeticGenus (fiberDivisorSection hp b) :=
  h.two_le_arithmeticGenus_fiber hp hs b

example (h : IsSurfaceOfGeneralType E M) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFiberAtlas e hp b hd).genus :=
  h.two_le_genus_regularFiber hp hs b e hd hc

example (h : IsEllipticSurface E M) : kodairaDimension E M ≤ 1 :=
  h.kodairaDimension_le_one

example (hg : arithmeticGenus (fiberDivisorSection hp b) = 0) : kodairaDimension E M = ⊥ :=
  kodairaDimension_eq_bot_of_arithmeticGenus_fiber_nonpos hp hs b d hg.le

example : algebraicDimension E M = 2 ↔
    ∃ S : Set M, IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S ∧
      ∃ Y : CompactNormalization E S, Function.Surjective (p ∘ Y.map) :=
  algebraicDimension_eq_two_iff_horizontal_curve hp hs d

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hn : ¬ (canonicalLine E M).IsTorsion)

example {s : L.sections} (hs : s ≠ 0) {x : M} (hx : s.val x = 0) :
    ∀ᶠ n : ℕ in Filter.atTop, finrank ℂ ((L.power n).homLine A).sections = 0 :=
  eventually_finrank_homLine_pow_zero hs hx A

example (g : L.IsNefOnCurves d) (hu : ¬ L.IsTorsion) :
    (∀ e : ℤ, e < 0 → finrank ℂ (L.power e).sections = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.negative_powers_or_second_excess ha hu

example : (∀ m : ℕ, 2 ≤ m → finrank ℂ (((canonicalLine E M).power m).cohomology 2) = 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_pluricanonical_or_excess ha h hn

example :
    (∀ m : ℕ, 2 ≤ m → (m : ℤ) * (m - 1) * canonicalSquare M d +
      2 * structureEulerChar E M ≤ 2 * (plurigenus E M m : ℤ)) ∨
      (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ q : ℕ, 3 ≤ q ∧ Nontrivial (holomorphicCohomology E M q) :=
  plurigenus_estimate_euler_or_excess ha h hn

example (g : A.IsNefOnCurves d) (hb : 0 < L.intersectionNumber d L)
    (hp : 0 < A.intersectionNumber d L) :
    (∀ᶠ n : ℕ in Filter.atTop, 0 < finrank ℂ (L.power n).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.positive_square_or_excess ha hb hp

example (g : L.IsNefOnCurves d) :
    0 ≤ L.intersectionNumber d L ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.square_nonneg_or_excess ha

example : IsMinimalSurface E M := isMinimalSurface_of_canonical_isNefOnCurves h

example (hk : kodairaDimension E M ≠ ⊥) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  isMinimalSurface_iff_canonical_isNefOnCurves d hk

example (hp : 0 < canonicalSquare M d) :
    kodairaDimension E M = 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_two_or_excess_of_canonicalSquare_pos ha h hp

example (hk : kodairaDimension E M = ⊥) :
    (canonicalSquare M d = 0 ∧ ¬ (canonicalLine E M).IsTorsion ∧
      finrank ℂ (holomorphicCohomology E M 2) = 0 ∧
      1 ≤ finrank ℂ (holomorphicCohomology E M 1)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_zero_case_or_excess ha h hk

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {A : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {κ : Type*} {B : LineCocycle E M κ}
variable (hx : algebraicDimension E M = 2) (ha : 0 < A.intersectionNumber d A)

example (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  orthogonal_nonpos_or_excess hx ha ho

example : A.intersectionNumber d A * L.intersectionNumber d L ≤ (A.intersectionNumber d L) ^ 2 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  index_inequality_or_excess hx ha L

example (he : A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2) :
    A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  proportional_or_excess_of_index_eq hx ha he B

example : (A.intersectionNumber d A * L.intersectionNumber d L = (A.intersectionNumber d L) ^ 2 ↔
      ∀ B : LineCocycle E M M, A.intersectionNumber d A * L.intersectionNumber d B =
      A.intersectionNumber d L * A.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  index_eq_iff_or_excess hx ha L

example (ho : A.intersectionNumber d L = 0)
    {s : L.sections} (hs : s ≠ 0) {x : M} (hz : s.val x = 0) :
    L.intersectionNumber d L < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  orthogonal_negative_or_excess hx ha ho hs hz

example (hl : L.intersectionNumber d L = 0)
    (hb : B.intersectionNumber d B = 0) (ho : L.intersectionNumber d B = 0)
    {τ : Type*} (J : LineCocycle E M τ) :
    A.intersectionNumber d B * L.intersectionNumber d J =
      A.intersectionNumber d L * B.intersectionNumber d J ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  isotropic_proportional_or_excess hx ha hl hb ho J

example (hl : 0 < L.intersectionNumber d L) {m : ℕ} (hm : 0 < m)
    {s : (L.power m).sections} (hs : s ≠ 0) :
    ∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2 :=
  quadratic_power_of_effective hl hm hs

example (h : A.IsNefOnCurves d) (hl : 0 < L.intersectionNumber d L) :
    (0 < A.intersectionNumber d L ∧ (∀ n : ℤ, n < 0 → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power n).sections ∧
        finrank ℂ (L.power n).sections ≤ C * (n + 1) ^ 2)) ∨
    (A.intersectionNumber d L < 0 ∧ (∀ n : ℤ, 0 < n → finrank ℂ (L.power n).sections = 0) ∧
      (∃ B C : ℕ, 0 < B ∧ 0 < C ∧ ∀ᶠ n : ℕ in Filter.atTop,
      (n + 1) ^ 2 ≤ B * finrank ℂ (L.power (-(n : ℤ))).sections ∧
        finrank ℂ (L.power (-(n : ℤ))).sections ≤ C * (n + 1) ^ 2)) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.positive_side_or_excess hx hl ha

end

section
open LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Function.Surjective p) (b : B)
variable {ι : Type*} {L : LineCocycle E M ι}

example [CompactSpace B] [ConnectedSpace B] (A : LineCocycle ℂ B ι) :
    (A.pullback hp).IsNefOnCurves d ↔ algebraicDimension E M ≤ 1 ∨ 0 ≤ A.degree :=
  isNefOnCurves_pullback_iff hp hs d A

example (f : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves d ↔ IsMinimalSurface E M ∧ kodairaDimension E M ≠ ⊥ :=
  f.canonical_isNefOnCurves_iff ha

example (f : IsEllipticSurface E M) :
    (canonicalLine E M).IsNefOnCurves d ↔
      IsMinimalSurface E M ∧ (algebraicDimension E M ≤ 1 ∨ kodairaDimension E M ≠ ⊥) :=
  f.canonical_curve_test

example (hc : ∀ c, IsConnected (p ⁻¹' {c})) :
    IsEllipticFibration E p ↔ arithmeticGenus (fiberDivisorSection hp b) = 1 :=
  isEllipticFibration_iff_arithmeticGenus_one hp hc b d

example : 2 ≤ arithmeticGenus (fiberDivisorSection hp b) :=
  two_le_arithmeticGenus_fiber_of_nef_of_bot ha h hk hp hs b

example (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) : 2 ≤ (regularFiberAtlas e hp b hd).genus :=
  two_le_genus_regularFiber_of_nef_of_bot ha h hk hp hs b e hd hc

example (hr : 1 < finrank ℂ L.sections) :
    0 < (canonicalLine E M).intersectionNumber d L :=
  canonical_intersection_pos_of_curve_map ha h hk hp hs hr

example (hsq : canonicalSquare M d = 0)
    (hz : (canonicalLine E M).intersectionNumber d L = 0) (n m : ℤ) :
    finrank ℂ ((L.power n).tensor ((canonicalLine E M).power m)).sections ≤ 1 :=
  finrank_canonical_twist_le_one_of_curve_map ha h hk hp hs hsq hz n m

example (hl : algebraicDimension E M ≤ 1) :
    IsMinimalSurface E M ↔ (canonicalLine E M).IsNefOnCurves d :=
  isMinimalSurface_iff_of_algebraicDimension_le_one d hl

example (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    algebraicDimension E M = 2 ∧ kodairaDimension E M = ⊥ :=
  hm.dimensions_of_not_canonical_nef hn

end

section
open LineCocycle TopologicalSpace
open scoped RiemannSphere Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  {X Y : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [ConnectedSpace X] [ConnectedSpace Y] {p : X → Y}
variable (h : IsModificationOffFinite E p) (d : 2 ≤ finrank ℂ E)

example {ι : Type*} (L : LineCocycle E X ι) (b : Y) :
    ∃ U : Opens Y, b ∈ U ∧ ∃ s : L.sectionsOn (fiberTube h.holomorphic.continuous U),
      ∀ V : Opens Y, ∀ j : V ≤ U, b ∈ V →
        L.restrictSections (fiberTube_mono h.holomorphic.continuous j) s ≠ 0 :=
  h.exists_nonzero_tube_section L b

example (u : meromorphicFunctions E X) :
    ∃ f : meromorphicFunctions E Y,
      meromorphicFunctions.pullback h.holomorphic h.surjective f = u :=
  (h.meromorphicPullback_bijective d).surjective u

example (f : meromorphicFunctions E Y) :
    h.meromorphicEquiv d f = meromorphicFunctions.pullback h.holomorphic h.surjective f :=
  h.meromorphicEquiv_apply d f

example : algebraicDimension E X = algebraicDimension E Y :=
  h.algebraicDimension_eq d

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) :
    algebraicDimension E (PointBlowup e a) = algebraicDimension E X :=
  PointBlowup.algebraicDimension_eq e a

example (hs : IsPointBlowdown E p) : algebraicDimension E X = algebraicDimension E Y :=
  hs.algebraicDimension_eq

example (hs : IsPointBlowdown E p) : kodairaDimension E X = kodairaDimension E Y :=
  hs.kodairaDimension_eq

example (hs : IsPointBlowdown E p) (n : ℕ) : plurigenus E X n = plurigenus E Y n :=
  hs.plurigenus_eq n

example {n : ℕ} (hs : IsBlowdownSequence E n p) :
    algebraicDimension E X = algebraicDimension E Y :=
  hs.algebraicDimension_eq

example (M : MinimalModel E X) :
    algebraicDimension E X = algebraicDimension E M.Space ∧
      kodairaDimension E X = kodairaDimension E M.Space :=
  ⟨M.algebraicDimension_eq,M.kodairaDimension_eq⟩

example (M : MinimalModel E X) (f : meromorphicFunctions E M.Space) :
    M.meromorphicEquiv.symm (meromorphicFunctions.pullback M.holomorphic M.surjective f) = f :=
  M.meromorphicEquiv.symm_apply_apply f

end

section
open LineCocycle CurveDivisor Function
variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)
variable {F Y : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace Y] [ChartedSpace F Y] {i : Y → X} {b : B}
  (hi : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ i)
  (hc : ∀ y, p (i y) = b)
  (hr : ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p (i y)))
variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y] [PreconnectedSpace Y]

example {a : ι} {x : X} (hx : x ∈ L.domain a) :
    L.coeff s.val a x • modelDifferential E ℂ (L.coeff t.val a) x -
      L.coeff t.val a x • modelDifferential E ℂ (L.coeff s.val a) x =
      L.factor (L.indexAt x) a x ^ 2 • sectionBracket s t x :=
  sectionBracket_change s t hx

example (y : Y) :
    sectionBracket (L.pullbackSections hi s) (L.pullbackSections hi t) y =
      (sectionBracket s t (i y)).comp (modelDifferential F E i y) :=
  sectionBracket_pullback hi s t y

example (x : X) :
    (relativeWronskian hp e s t).val x =
      planeWedge e (modelDifferential E ℂ p x) (sectionBracket s t x) :=
  relativeWronskian_apply hp e s t x

example (h : relativeWronskian hp e s t = 0) {y : Y} (hs : s.val (i y) ≠ 0) :
    L.pullbackSections hi t = (t.val (i y) / s.val (i y)) • L.pullbackSections hi s :=
  eq_smul_on_fiber_of_relativeWronskian_eq_zero hp e s t hi hc hr h hs

example (hj : Injective (L.pullbackSections hi)) (hs : s ≠ 0) :
    LinearMap.ker (relativeWronskian hp e s) = Submodule.span ℂ {s} :=
  ker_relativeWronskian_eq_span hp e s hi hc hr hj hs

example [FiniteDimensional ℂ L.sections] [FiniteDimensional ℂ (L.wronskianLine hp).sections]
    (hj : Injective (L.pullbackSections hi)) :
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 :=
  finrank_le_wronskianLine_add_one L hp e hi hc hr hj

end

section
open LineCocycle CurveDivisor Function
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (b : B) (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {b}))
variable (d : finrank ℂ E = 2)

example {ι : Type*} (A : LineCocycle E X ι) (hn : Subsingleton A.sections) :
    let L := ((line (point b)).pullback hp).tensor A
    finrank ℂ L.sections ≤ finrank ℂ (L.wronskianLine hp).sections + 1 :=
  finrank_add_fiber_le hp b hr hc d A hn

example (m : ℤ) :
    let K := canonicalLine E X
    let F := (line (point b)).pullback hp
    K.intersectionNumber d ((F.tensor (K.power m)).wronskianLine hp) =
      (2 * m + 1) * canonicalSquare X d + (4 - 2 * (curveGenus B : ℤ)) *
        K.intersectionNumber d F :=
  canonical_intersection_wronskian_add_fiber hp b d m

end

section
open LineCocycle CurveDivisor Function
variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (e : Basis (Fin 2) ℂ E) (s t : L.sections)
example (x : X) (hd : modelDifferential E ℂ p x = e.coord 0)
    (hb : sectionBracket s t x = e.coord 1) :
    (relativeWronskian hp e s t).val x = 1 := by
  rw [relativeWronskian_apply, hd, hb, planeWedge_coord]

end

section
open Function LineCocycle CurveDivisor
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
  (ha : algebraicDimension E M = 2)
  (h : (canonicalLine E M).IsNefOnCurves d)
  (hk : kodairaDimension E M = ⊥)
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B)
variable (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b}))
variable (hz : canonicalSquare M d = 0) (hg : 2 ≤ curveGenus B)

example : let F := (line (point b)).pullback hp
    F.intersectionNumber d F = 0 :=
  fiber_line_square_zero hp hs b d

example (m : ℤ) :
    let K := canonicalLine E M
    let F := (line (point b)).pullback hp
    finrank ℂ ((F.tensor (K.power m)).wronskianLine hp).sections ≤ 1 :=
  finrank_wronskianLine_le_one_of_high_genus ha h hk hp hs b hz hg m

example {m : ℕ} (hm : 0 < m) :
    finrank ℂ (((line (point b)).pullback hp).tensor ((canonicalLine E M).power m)).sections ≤ 2 :=
  finrank_canonical_add_fiber_le_two ha h hk hp hs b hz hg hr hc hm

example {m : ℕ} (hm : finrank ℂ (holomorphicCohomology E M 1) + 2 ≤ m) :
    let L := ((line (point b)).pullback hp).tensor ((canonicalLine E M).power m)
    finrank ℂ (L.homLine (canonicalLine E M)).sections = 0 ∧ 0 < finrank ℂ (L.cohomology 2) :=
  ⟨finrank_dual_canonical_twist_eq_zero hz h
      (canonical_intersection_fiber_pos_of_nef_of_bot ha h hk hp hs b) (m : ℤ),
    second_canonical_add_fiber_pos ha h hk hp hs b hz hg hr hc hm⟩

example : curveGenus B ≤ 1 ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  curveGenus_le_one_or_excess ha h hk hp hs

example : kodairaDimension E M ≠ ⊥ ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_ne_bot_or_excess_of_high_genus ha h hp hs hg

example [CompactSpace B] [ConnectedSpace B] {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [T2Space C] [ConnectedSpace C]
    {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) :
    curveGenus B ≤ curveGenus C :=
  curveGenus_le_of_surjective hr hs

end

section
open BinaryIntersection

example (r N : ℝ) (h : 0 < r) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
      0 ≤ (m : ℝ) - n * r ∧ (m : ℝ) - n * r < 1 / 4 :=
  exists_upper_approximation h N

example : ∃ r : ℝ, 0 < r ∧ 5 + 2 * (-2) * r + 0 * r ^ 2 = 0 ∧
    0 < 5 + (-2) * r ∧ -2 + 0 * r < 0 :=
  exists_boundary_slope (by norm_num) (by norm_num) (by norm_num)

example (T : ℤ) (N : ℝ) :
    ∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧ 0 < 2 * n + -1 * m ∧ -1 * n + -1 * m < 0 ∧
      n * (2 * n + -1 * m) + m * (-1 * n + -1 * m) ≤ 0 ∧
      T < n * (2 * n + -1 * m) + m * (-1 * n + -1 * m) - (-1 * n + -1 * m) :=
  exists_pair_of_strict_index (by norm_num) (by norm_num) (by norm_num) T N

end

section
open LineCocycle
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

example {S : Set M} {s : L.sections} (hr : L.IsReducedSection s S)
    (hc : IsIrreducibleAnalyticSubset E S)
    (hn : (canonicalLine E M).intersectionNumber d L < 0) :
    L.IsNefOnCurves d :=
  hr.isNefOnCurves_of_canonical_neg hm hc hn

example {n m : ℤ} (hn : 0 ≤ n) (hp : 0 ≤ m)
    {s : ((H.power n).tensor ((canonicalLine E M).power m)).sections} (hs : s ≠ 0) :
    ((H.power n).tensor ((canonicalLine E M).power m)).IsNefOnCurves d :=
  h.adjoint_of_effective hm hn hp (dense_nonzero hs)

example (hl : 0 ≤ H.intersectionNumber d L) :
    finrank ℂ (L.homLine (canonicalLine E M)).sections = 0 :=
  h.finrank_hom_canonical_zero_of_nonneg hk hl

example (t : ℕ) (N : ℝ) :
    (∃ n m : ℤ, 0 < n ∧ 0 < m ∧ N < n ∧
        let D := (H.power n).tensor ((canonicalLine E M).power m)
        0 < H.intersectionNumber d D ∧ (canonicalLine E M).intersectionNumber d D < 0 ∧
          D.IsNefOnCurves d ∧ D.intersectionNumber d D = 0 ∧ t < finrank ℂ D.sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_isotropic_adjoint_or_excess hm ha hp hk hi t N

example (hl : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hn : (canonicalLine E M).intersectionNumber d L < 0)
    {s : L.sections} (D : IsCompactDivisor s) :
    ∃ i : ↥(divisorComponents s),
      let A := (D.component i).reducedLine
      L.intersectionNumber d A = 0 ∧ A.intersectionNumber d A = 0 ∧
        (canonicalLine E M).intersectionNumber d A = -2 ∧
        ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
          range f = i.val ∧ HasNormalDegree E f 0 :=
  hl.exists_rational_component hm hz hn D

example : (∃ (f : RiemannSphere → M) (hf : IsEmbeddedRationalCurve E f),
      HasNormalDegree E f 0 ∧ 0 < H.degreeOnCurve hf.holomorphic ∧
      IsGreatest {u : ℝ | ∀ (T : Set M) (A : IsAnalyticHypersurface E T),
        IsIrreducibleAnalyticSubset E T →
          0 ≤ (H.intersectionNumber d A.reducedLine : ℝ) +
            u * (canonicalLine E M).intersectionNumber d A.reducedLine}
        (H.degreeOnCurve hf.holomorphic / (2 : ℝ))) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.half_integral_threshold_or_excess hm ha hp hk hi

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
  (hm : IsMinimalSurface E M) (ha : algebraicDimension E M = 2) (h : H.IsNefOnCurves d)
  (hp : 0 < H.intersectionNumber d H)
  (hk : (canonicalLine E M).intersectionNumber d H < 0)
  (hi : H.intersectionNumber d H * canonicalSquare M d <
    ((canonicalLine E M).intersectionNumber d H) ^ 2)

example {s : L.sections} {u : H.sections} (hs : s ≠ 0)
    (hz : L.intersectionNumber d L = 0) (hn : (canonicalLine E M).intersectionNumber d L < 0)
    (ho : L.intersectionNumber d H = 0) (hi : H.intersectionNumber d H = 0)
    (hu : u ≠ 0) {x : M} (hx : u.val x = 0) :
    (canonicalLine E M).intersectionNumber d H < 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_neg_of_orthogonal_isotropic_or_excess ha hz hn hs ho hi hu hx

example (g : L.IsNefOnCurves d) (hz : L.intersectionNumber d L = 0)
    (hk : (canonicalLine E M).intersectionNumber d L < 0)
    {s t : L.sections} (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s) :
    (∃ (A : LineCocycle E M M) (p q : A.sections) (b : A.Hom L),
      b.mapSections q = s ∧ b.mapSections p = t ∧
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
      A.intersectionNumber d A = 0 ∧ A.intersectionNumber d (A.homLine L) = 0 ∧
      (A.homLine L).intersectionNumber d (A.homLine L) = 0 ∧
      (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  g.exists_free_negative_factor_or_excess ha hz hk hs hn

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_negative_pencil_of_strict_index_or_excess hm ha hp hk hi

example (hz : H.intersectionNumber d H = 0) (t : ℕ) :
    (∃ m : ℕ, 0 < m ∧ t < finrank ℂ (H.power m).sections) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.many_sections_of_isotropic_or_excess ha hz hk t

example (hz : H.intersectionNumber d H = 0) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.exists_negative_pencil_of_isotropic_or_excess ha hz hk

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  h.negative_pencil_or_proportional_or_excess hm ha hk

example (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  negative_pencil_or_proportional_curve_or_excess hm hn

example (hn : ¬ (canonicalLine E M).IsNefOnCurves d)
    (hz : canonicalSquare M d ≤ 0) :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_negative_pencil_of_canonicalSquare_nonpos_or_excess hm hn hz

end

section
open LineCocycle RiemannSphere Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} {ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι}
  (s t : L.sections) (h : commonZeros s t = ∅)
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {r : B → RiemannSphere} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (he : r ∘ p = pencilMap s t h)
  (d : finrank ℂ E = 2)

example :
    let hp := contMDiff_pencilMap s t h
    ∃! e : L.Iso (hyperplane.pullback hp),
      e.sectionsEquiv s = hyperplane.pullbackSections hp (linearForm 1 0) ∧
      e.sectionsEquiv t = hyperplane.pullbackSections hp (linearForm 0 1) :=
  existsUnique_pencilMap_iso s t h

example (b : B) {κ : Type*} (A : LineCocycle E M κ) :
    A.intersectionNumber d L = (TauCeti.RiemannSurface.degree r : ℤ) *
      A.intersectionNumber d ((line (point b)).pullback hp) :=
  intersectionNumber_pencil_factor s t h hp hr he d b A

example (hn : (canonicalLine E M).intersectionNumber d L < 0) (b : B) :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0 :=
  intersectionNumber_pencil_factor_neg s t h hp hr he d hn b

variable [ConnectedSpace M] (hm : IsMinimalSurface E M) (ht : t ≠ 0)
  (hi : ∀ c : ℂ, s ≠ c • t) (hn : (canonicalLine E M).intersectionNumber d L < 0)

example : (2 : ℤ) ∣ (canonicalLine E M).intersectionNumber d L := by
  obtain ⟨_,_,_,_,_,_,_,_,_,u,_,_,_,_,_,he,_⟩ :=
    exists_rational_factor_of_negative_pencil s t h d hm hn ht hi
  exact ⟨-(TauCeti.RiemannSurface.degree u : ℤ),by rw [he]; ring⟩

end

section
open LineCocycle Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (d : finrank ℂ E = 2) (b : B)
variable (hn : (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) < 0)

example :
    (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
      arithmeticGenus (fiberDivisorSection hp b) = 0 :=
  canonical_degree_of_negative_fiber hp hs hc d b hn

example (hz : arithmeticGenus (fiberDivisorSection hp b) = 0) :
    fiberMultiplicity hp hs b = 1 :=
  fiberMultiplicity_one_of_arithmeticGenus_zero hp hs b d hz

example (hm : IsRelativelyMinimal E p) : (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :=
  (regular_fiber_of_negative_degree hp hs hc d b hm hn).2.2.2.1

example (hm : IsRelativelyMinimal E p) :
    ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
      range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0 :=
  (regular_fiber_of_negative_degree hp hs hc d b hm hn).2.2.2.2

example (hm : IsMinimalSurface E M) (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (∃ (S : Set M) (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S ∧
      let H := C.reducedLine
      H.IsNefOnCurves d ∧ (canonicalLine E M).intersectionNumber d H < 0 ∧
      (0 < H.intersectionNumber d H ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d H *
        (canonicalLine E M).intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d H * H.intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_fibers_or_proportional_curve_or_excess hm hn

end

section
open LineCocycle Function CurveDivisor
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}
  {d : finrank ℂ E = 2}
variable {ν : Type*} {F : LineCocycle E M ν} {u : F.sections}
  (h : (H.power (-1)).IsNefOnCurves d)
  (hc : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → H.intersectionNumber d C.reducedLine < 0 →
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        C.reducedLine.intersectionNumber d B = 0)
  (hu : Dense {x | u.val x ≠ 0}) (hp : 0 < F.intersectionNumber d F)
  (hf : ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
      F.intersectionNumber d B = 0)
  (hh : 0 < H.intersectionNumber d H) (hm : IsMinimalSurface E M)
  (hn : ¬ (canonicalLine E M).IsNefOnCurves d)

example (ha : algebraicDimension E M = 2) (L : LineCocycle E M ι) :
    ∃ (A B : LineCocycle E M M) (s : A.sections) (t : B.sections),
      s ≠ 0 ∧ t ≠ 0 ∧ Nonempty (L.Iso (B.homLine A)) :=
  exists_effective_difference_of_algebraicDimension_two d ha L

example {s : L.sections} (hs : s ≠ 0) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        R.intersectionNumber d B = L.intersectionNumber d B :=
  exists_orthogonal_residual h hc hs

example (L : LineCocycle E M ι) :
    ∃ (R : LineCocycle E M M) (r : R.sections), r ≠ 0 ∧
      H.intersectionNumber d R = 0 ∧
      ∀ B : LineCocycle E M M, H.intersectionNumber d B = 0 →
        (L.tensor R).intersectionNumber d B = 0 :=
  exists_effective_orthogonal_complement h hc hu hp hf L

example {s : L.sections} (hs : s ≠ 0) (ho : H.intersectionNumber d L = 0) :
    (∀ x, s.val x ≠ 0) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  nowhere_zero_of_orthogonal_or_excess h hc hu hp hf hh hs ho

example (L : LineCocycle E M ι) {κ : Type*} (B : LineCocycle E M κ) :
    H.intersectionNumber d H * L.intersectionNumber d B =
      H.intersectionNumber d L * H.intersectionNumber d B ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_pairing_or_excess h hc hu hp hf hh L B

example :
    (∃ (A : LineCocycle E M M) (p q : A.sections),
      commonZeros p q = ∅ ∧ q ≠ 0 ∧ (∀ c : ℂ, p ≠ c • q) ∧
        A.intersectionNumber d A = 0 ∧ (canonicalLine E M).intersectionNumber d A < 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  negative_pencil_or_rank_one_or_excess hm hn

example (he : (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))
    (A : LineCocycle E M ι) (B : LineCocycle E M μ) :
    canonicalSquare M d * A.intersectionNumber d B =
      (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B :=
  rank_one_pairing_of_centered he A B

example (hr : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) {x : M} (hx : s.val x = 0) :
    0 < L.intersectionNumber d L :=
  positive_square_of_rank_one hr hs hx

example (hr : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) :
    ¬ Surjective p :=
  not_surjective_to_curve_of_rank_one hr hp

example :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
        (hs : Surjective p), IsProperMap p ∧ (∀ b, IsConnected (p ⁻¹' {b})) ∧
        (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
        ∀ b, (canonicalLine E M).intersectionNumber d ((line (point b)).pullback hp) = -2 ∧
          arithmeticGenus (fiberDivisorSection hp b) = 0 ∧
          fiberMultiplicity hp hs b = 1 ∧
          ∃ f : RiemannSphere → M, IsEmbeddedRationalCurve E f ∧
            range f = p ⁻¹' {b} ∧ HasNormalDegree E f 0) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_fibers_or_rank_one_or_excess hm hn

end

section
open Function Set LineCocycle
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable {σ τ ρ : B → M}
  (hσ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ σ) (hsσ : LeftInverse p σ)
  (hτ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ τ) (hsτ : LeftInverse p τ)
  (hρ : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ ρ) (hsρ : LeftInverse p ρ)
variable [T2Space M] [T2Space B] [PreconnectedSpace M] [Nontrivial B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
  (h₀ : ∀ b, σ b ≠ τ b) (h₁ : ∀ b, σ b ≠ ρ b) (h₂ : ∀ b, τ b ≠ ρ b)
variable (e : E ≃ₗ[ℂ] ℂ × ℂ) {L K : LineCocycle E M M} {s : L.sections} {t : K.sections}

example [CompactSpace B] [ConnectedSpace B] {f : B → RiemannSphere}
    (h : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hdeg : (RiemannSphere.hyperplane.pullback h).degree = 1) :
    Bijective f ∧ IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ f :=
  ⟨RiemannSphere.bijective_of_degree_one h hdeg,
    RiemannSphere.isLocalDiffeomorph_of_degree_one h hdeg⟩

example : ∃ (L : LineCocycle E M M) (s : L.sections), IsDefiningSection s (range σ) :=
  exists_definingSection_of_section hp hσ hsσ e

example (hs : IsDefiningSection s (range σ)) {i : RiemannSphere → M}
    (hi : IsEmbeddedRationalCurve E i) {b : B} (hr : range i = p ⁻¹' {b}) :
    (L.pullback hi.holomorphic).degree = 1 :=
  hs.degree_pullback_fiber hp hσ hsσ (e.finrank_eq.trans (by simp [finrank_prod]))
    hi.holomorphic hi.embedding.injective hi.immersion hr

example (hs : IsDefiningSection s (range σ)) (ht : IsDefiningSection t (range τ)) :
    Nonempty (L.Iso K) :=
  iso_of_rational_section_divisors hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf e hs ht h₁ h₂

example :
    ∃ q : M → RiemannSphere, ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      (∀ b, q (σ b) = ↑(0 : ℂ)) ∧ (∀ b, q (τ b) = RiemannSphere.infinity) ∧
      ∀ (b : B) (i : RiemannSphere → M), IsEmbeddedRationalCurve E i →
        range i = p ⁻¹' {b} → Bijective (q ∘ i) ∧
        ∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ) (q ∘ i) x) :=
  exists_fiberPencil_of_three_sections hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂ e

example :
    ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) M (B × RiemannSphere) ∞,
      (∀ x, (d x).1 = p x) ∧
      (∀ b, d (σ b) = (b,↑(0 : ℂ))) ∧ (∀ b, d (τ b) = (b,RiemannSphere.infinity)) :=
  exists_rational_product_of_three_sections hp hσ hsσ hτ hsτ hρ hsρ hpr hd hf h₀ h₁ h₂ e

end

section
open Function Set LineCocycle TopologicalSpace
open scoped RiemannSphere
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
variable {p : M → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
variable [T2Space M] [T2Space B]
  (hpr : IsProperMap p)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hf : ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
    range i = p ⁻¹' {b})
variable (d : finrank ℂ E = 2)

example (e : E ≃ₗ[ℂ] ℂ × ℂ) {ι : Type} [Finite ι] {b : B} {x : ι → M}
    (hx : Injective x) (hb : ∀ i, p (x i) = b) :
    ∃ (U : Opens B) (h : b ∈ U), IsConnected (U : Set B) ∧
      ∃ g : ι → U → fiberTube hp.continuous U,
        (∀ i, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ (g i)) ∧
        (∀ i, LeftInverse (tubeProjection hp.continuous U) (g i)) ∧
        (∀ i, (g i ⟨b,h⟩).val = x i) ∧ ∀ z, Injective (fun i ↦ g i z) :=
  exists_disjoint_sections_of_regular_points hp e hx hb (fun i ↦ hd (x i))

example (U : Opens B) :
    ∀ b : U, ∃ j : RiemannSphere → fiberTube hp.continuous U,
      IsEmbeddedRationalCurve E j ∧ range j = tubeProjection hp.continuous U ⁻¹' {b} :=
  rational_fibers_tubeProjection hp hf U

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : B) :
    ∃ U : Opens B, b ∈ U ∧ IsConnected (U : Set B) ∧
      ∃ d : Diffeomorph 𝓘(ℂ,E) (𝓘(ℂ).prod 𝓘(ℂ)) (fiberTube hp.continuous U)
          (U × RiemannSphere) ∞,
        ∀ x, (d x).1 = tubeProjection hp.continuous U x :=
  exists_rational_fiberTube_product hp hpr hd hf e b

example : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p :=
  isHolomorphicFiberBundle_of_rational_fibers hp hpr hd hf d

example :
    IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p ↔
      (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) ∧
      ∀ b : B, ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧
        range i = p ⁻¹' {b} :=
  isHolomorphicFiberBundle_sphere_iff hp hpr d

example [CompactSpace M] [ConnectedSpace M] (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_rank_one_or_excess hm hn

end

section
open Function Set LineCocycle RiemannSphere
variable {a b c d u v w t : ℂ} (h : a * d - b * c ≠ 0) (k : u * t - v * w ≠ 0)

example (s : hyperplane.sections) :
    s = linearForm (s.val infinity) (s.val ↑(0 : ℂ)) :=
  eq_linearForm s

example : Bijective (fractionalLinear a b c d h) ∧
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ∞ (fractionalLinear a b c d h) :=
  fractionalLinear_biholomorphic h

example (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :
    ∃ (a b c d : ℂ) (h : a * d - b * c ≠ 0), (f : RiemannSphere → RiemannSphere) =
      fractionalLinear a b c d h :=
  exists_fractionalLinear f

example (f : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) {x y : ℂ}
    (hi : HasHomogeneousCoordinates (f infinity) a c)
    (hz : HasHomogeneousCoordinates (f ↑(0 : ℂ)) b d)
    (ho : HasHomogeneousCoordinates (f ↑(1 : ℂ)) x y) :
    let r := x * d - b * y
    let s := a * y - x * c
    ∃ h : (r*a) * (s*d) - (s*b) * (r*c) ≠ 0,
      (f : RiemannSphere → RiemannSphere) = fractionalLinear (r*a) (s*b) (r*c) (s*d) h :=
  fractionalLinear_of_three_points f hi hz ho

example :
    ∃ l : (a*u+b*w)*(c*v+d*t)-(a*v+b*t)*(c*u+d*w) ≠ 0,
      fractionalLinear a b c d h ∘ fractionalLinear u v w t k =
        fractionalLinear (a*u+b*w) (a*v+b*t) (c*u+d*w) (c*v+d*t) l :=
  fractionalLinear_comp h k

example :
    fractionalLinear u v w t k = fractionalLinear a b c d h ↔
      ∃ r : ℂ, r ≠ 0 ∧ u = r*a ∧ v = r*b ∧ w = r*c ∧ t = r*d :=
  fractionalLinear_eq_iff h k

end

section
open Function Set RiemannSphere
variable {E D M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace B] [ChartedSpace D B]
  {p : M → B} {U U' : Set B} {b₀ : B}
variable (s : HolomorphicBundleChart E D ℂ RiemannSphere p U)
  (t : HolomorphicBundleChart E D ℂ RiemannSphere p U')

example {f : B → RiemannSphere → RiemannSphere}
    (hf : ∀ t ∈ U, ∃ e : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere, f t = e)
    (hi : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t infinity) U)
    (hz : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(0 : ℂ)) U)
    (h₁ : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ (fun t ↦ f t ↑(1 : ℂ)) U)
    (ho : IsOpen U) (hb₀ : b₀ ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ t ∈ V, ∃ h : a t * d t - b t * c t ≠ 0,
          f t = fractionalLinear (a t) (b t) (c t) (d t) h :=
  exists_local_fractionalLinear hf hi hz h₁ ho hb₀

example {a b c d u v w t : B → ℂ}
    (ha : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a U) (hb : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b U)
    (hc : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c U) (hd : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d U)
    (hu : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ u U) (hv : ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ v U)
    (he : ∀ x ∈ U, ∃ (h : a x * d x - b x * c x ≠ 0) (k : u x * t x - v x * w x ≠ 0),
      fractionalLinear (u x) (v x) (w x) (t x) k =
        fractionalLinear (a x) (b x) (c x) (d x) h) :
    ∃ r : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ r U ∧
      ∀ x ∈ U, r x ≠ 0 ∧ u x = r x*a x ∧ v x = r x*b x ∧
        w x = r x*c x ∧ t x = r x*d x :=
  exists_scale_of_fractionalLinear_eq ha hb hc hd hu hv he

example (hb₀ : b₀ ∈ U ∩ U') :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ U ∩ U' ∧
      ∃ a b c d : B → ℂ, ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ a V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ b V ∧ ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ c V ∧
        ContMDiffOn 𝓘(ℂ,D) 𝓘(ℂ) ∞ d V ∧
        ∀ x ∈ V, ∃ h : a x * d x - b x * c x ≠ 0,
          s.change t x = fractionalLinear (a x) (b x) (c x) (d x) h :=
  s.exists_fractionalLinear_change t hb₀

end

section
open LineCocycle Function
variable {G : Type*} [AddCommGroup G] [Module ℤ G] [Module.Finite ℤ G]
  {B : LinearMap.BilinForm ℤ G} (hs : B.IsSymm) (hu : Surjective B)
  {k : G} (hk : 0 < B k k)
  (hp : ∀ x y, B k k * B x y = B k x * B k y)

example : finrank ℤ G = 1 :=
  finrank_eq_one_of_pairing hs hu hk hp

example : ∃ x : G, B x x = 1 :=
  exists_square_one_of_pairing hs hu hk hp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))

example : ((canonicalLine E M).power (-1)).IsNefOnCurves d :=
  anticanonical_isNefOnCurves_of_rank_one h

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    Surjective (fun A : LineCocycle E M M ↦ surfaceIntegralDuality M d A.firstChern) :=
  surjective_surfaceIntegralDuality_firstChern d h₂

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 :=
  bettiNumber_two_and_square_one h₂ h.1 h.2.2

example (h₂ : Subsingleton (holomorphicCohomology E M 2)) :
    bettiNumber M 2 = 1 ∧ ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
      (canonicalLine E M).intersectionNumber d H < 0 :=
  exists_square_one_negative_of_rank_one h h₂

example {ι : Type*} {H : LineCocycle E M ι} (hs : H.intersectionNumber d H = 1) :
    Odd (-(canonicalLine E M).intersectionNumber d H) :=
  odd_canonical_degree_of_square_one ha hs

example :
    (bettiNumber M 2 = 1 ∧ Subsingleton (holomorphicCohomology E M 2) ∧
      ∃ (H : LineCocycle E M M) (r : ℤ), 0 < r ∧ Odd r ∧ H.intersectionNumber d H = 1 ∧
        (canonicalLine E M).intersectionNumber d H = -r ∧ canonicalSquare M d = r^2 ∧
        (∀ A : LineCocycle E M M, (canonicalLine E M).intersectionNumber d A =
          -r * H.intersectionNumber d A) ∧
        ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
          IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_generator_or_excess ha h

example :
    (bettiNumber M 2 = 1 ∧ 0 < canonicalSquare M d ∧ canonicalSquare M d % 8 = 1) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_congruence_or_excess ha h

end

section
open Function LineCocycle
open scoped RiemannSphere

example {M Y : Type*} {p : Y → M} {S : Set M} (h : S.Finite)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    (hf : (p ⁻¹' S).Finite) (f : M → ℤ) :
    ∑ y ∈ hf.toFinset, f (p y) = (n : ℤ) * ∑ x ∈ h.toFinset, f x :=
  sum_preimage_of_card_fiber h hn hc hf f

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) {κ : Type*} (P : LineCocycle E Y κ) :
    ∃ A : LineCocycle E M M, ∀ (I : Type*) (L : LineCocycle E M I),
      (L.pullback hp).intersectionNumber d P = L.intersectionNumber d A :=
  exists_intersectionNumber_pushforward d h₂ hp P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n)
    {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
    {s : L.sections} {t : K.sections}
    (hs : Dense {x | s.val x ≠ 0}) (hf : (commonZeros s t).Finite) :
    (L.pullback hp.contMDiff).intersectionNumber d (K.pullback hp.contMDiff) =
      (n : ℤ) * L.intersectionNumber d K :=
  intersectionNumber_pullback_of_finite_commonZeros d hp hn hc hs hf

example (h₂ : Subsingleton (holomorphicCohomology E M 2))
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) {ι : Type} (A : LineCocycle E M ι)
    {κ : Type*} (P : LineCocycle E Y κ) :
    canonicalSquare M d * (A.pullback hp).intersectionNumber d P =
      (canonicalLine E M).intersectionNumber d A *
        ((canonicalLine E M).pullback hp).intersectionNumber d P :=
  intersectionNumber_pullback_rank_one h₂ he hp A P

example (ha : algebraicDimension E M = 2)
    (h₂ : Subsingleton (holomorphicCohomology E M 2)) (h : 0 < canonicalSquare M d)
    (he : ∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    canonicalSquare Y d = n * canonicalSquare M d :=
  canonicalSquare_cover_of_rank_one ha h₂ h he hp hn hc

example (m : MinimalModel E M) (he : canonicalSquare M d % 8 = 2)
    (he' : canonicalSquare m.Space d % 8 = 1) :
    m.steps % 8 = 7 :=
  m.steps_mod_of_canonicalSquare he he'

example (m : MinimalModel E M)
    (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : 0 < canonicalSquare M d) (he : canonicalSquare M d % 8 = 2)
    (hb : (bettiNumber M 2).toNat < 8) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  m.rational_bundle_of_congruence_or_excess ha hk h he hb

example (ha : algebraicDimension E M = 2) (hk : kodairaDimension E M = ⊥)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p)
    (hc : ∀ x, Nat.card {y : Y // p y = x} = 2)
    (hb : (bettiNumber Y 2).toNat < 8) (m : MinimalModel E Y) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_of_double_cover_or_excess ha hk h hp hc hb m

end

section
open LineCocycle
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (d : finrank ℂ E = 2) (hp : IsCoveringMap p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ x, Nat.card {y : Y // p y = x} = n) :
    (2 - 2 * ((firstBettiNumber Y).toNat : ℤ) + (bettiNumber Y 2).toNat) =
      n * (2 - 2 * ((firstBettiNumber M).toNat : ℤ) + (bettiNumber M 2).toNat) :=
  bettiNumbers_of_finite_surface_cover d hp hn hc

example (d : finrank ℂ E = 2)
    (hp : IsCoveringMap p) (hc : ∀ x, Nat.card {y : Y // p y = x} = 2) (hb : bettiNumber M 2 = 1)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (he : (finrank ℂ (holomorphicCohomology E Y 1) : ℤ) - 1 =
      2 * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ)) :
    (bettiNumber Y 2).toNat ≤ 4 :=
  secondBetti_bound_of_double_irregularity d hp hc hb hq he

variable {ι : Type*} {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

example (h : L.IsTorsion) (d : finrank ℂ E = 2)
    (ha : algebraicDimension E M = 2) (i : ℤ) :
    ((finrank ℂ (L.power i).sections : ℤ) - finrank ℂ ((L.power i).cohomology 1) +
      finrank ℂ ((L.power i).cohomology 2)) =
      (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) :=
  h.three_terms_power d ha i

example {κ : Type*} {P : LineCocycle E M κ}
    (hp : P.IsNefOnCurves d) (hk : (canonicalLine E M).intersectionNumber d P < 0) :
    finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2) = 0 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.second_vanishes_or_excess hp hk

example [ConnectedSpace (L.Root s hn hs)] (d : finrank ℂ E = 2) (ha : algebraicDimension E M = 2) :
    (1 - (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 2)) =
      n * (1 - (finrank ℂ (holomorphicCohomology E M 1) : ℤ) +
      finrank ℂ (holomorphicCohomology E M 2)) :=
  Root.three_terms_eq_mul d ha

example [ConnectedSpace (L.Root s hn hs)] (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (finrank ℂ (holomorphicCohomology E (L.Root s hn hs) 1) : ℤ) - 1 =
      n * (finrank ℂ (holomorphicCohomology E M 1) - 1 : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.irregularity_of_rank_one_or_excess ha h

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    kodairaDimension E M = ⊥ :=
  kodairaDimension_eq_bot_of_rank_one h

end

section
open LineCocycle
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {L : LineCocycle E M ι}
  {s : (L.power (2 : ℕ)).sections} {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}
variable [ConnectedSpace (L.Root s hn hs)]

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (bettiNumber (L.Root s hn hs) 2).toNat ≤ 4 ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.secondBetti_le_four_of_rank_one_or_excess ha hq h

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (m : MinimalModel E (L.Root s hn hs)) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : m.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  Root.rational_bundle_of_rank_one_or_excess ha hq h m

end

section
open Function LineCocycle

example {X B : Type} [TopologicalSpace X] [TopologicalSpace B] [PathConnectedSpace B]
    {p : C(X,B)} (h : HasLocalProducts p) (b : B)
    [PathConnectedSpace ↥(p ⁻¹' {b})] [Subsingleton (FirstHomology ↥(p ⁻¹' {b}))] :
    Bijective (FirstHomology.map p) :=
  h.bijective_firstHomology b

section
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] {p : M → B}

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber M = firstBettiNumber B :=
  h.firstBettiNumber_eq_of_sphere

example [CompactSpace B] (hb : 0 < firstBettiNumber B)
    {g : RiemannSphere → B} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g) (z w : RiemannSphere) :
    g z = g w :=
  eq_of_sphere_map_of_firstBettiNumber_pos hb hg z w

end

section
open scoped RiemannSphere

variable {E F : Type*} {M Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace M] [ChartedSpace F M] [TopologicalSpace Y] [ChartedSpace E Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ Y] {p : Y → M} [PreconnectedSpace Y]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [ConnectedSpace B] [CompactSpace B]

example {S T : Set Y} (h : IsAnalyticHypersurface E S) (k : IsAnalyticHypersurface E T) :
    IsAnalyticHypersurface E (S ∪ T) :=
  h.union k

example {S : Set Y} (h : IsAnalyticHypersurface E S)
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y) :
    IsAnalyticHypersurface F (p '' S) :=
  h.image_of_pair hp hs hσ hpair

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (hb : 0 < firstBettiNumber B) {f : Y → B} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hu : Surjective f)
    {b : B} {i : RiemannSphere → Y} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (he : range i = f ⁻¹' {b}) :
    ∃ S T : Set M, IsAnalyticHypersurface F S ∧ IsAnalyticHypersurface F T ∧
      S.Nonempty ∧ T.Nonempty ∧ Disjoint S T :=
  exists_disjoint_hypersurfaces_of_pair hp hs hσ hpair hb hf hu hi he

end

section
open scoped RiemannSphere

variable {E Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace Y] [ChartedSpace E Y] [TopologicalSpace Z] [ChartedSpace E Z] [T2Space Z]
  {π : Y → Z}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]

example (hπ : IsModificationOffFinite E π) {f : Z → B}
    (hf : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere f) :
    ∃ A : Set B, A.Finite ∧ ∀ b ∉ A,
      ∃ i : RiemannSphere → Y, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i ∧
      range i = (f ∘ π) ⁻¹' {b} :=
  hπ.exists_rational_fibers hf

end

section
open scoped RiemannSphere ENat

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {p : Y → M}

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    {S T : Set M}
    (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
    (hs : S.Nonempty) (ht : T.Nonempty) :
    (S ∩ T).Nonempty :=
  inter_nonempty_of_rank_one h hS hT hs ht

example (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p) (hs : Surjective p)
    {σ : Y → Y} (hσ : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ)
    (hpair : ∀ x y, p x = p y ↔ x = y ∨ σ x = y)
    (m : MinimalModel E Y)
    {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B]
    {f : m.Space → B} (hf : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere f) :
    firstBettiNumber M = 0 :=
  firstBettiNumber_eq_zero_of_ruled_pair_of_rank_one h hp hs hσ hpair m hf

example (ha : algebraicDimension E M = 2)
    (hq : ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ≤ firstBettiNumber M + 1)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    firstBettiNumber M = 0 ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  firstBettiNumber_eq_zero_of_rank_one_or_excess ha hq h

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_invariants_or_obstruction ha h

end

section
variable {E ι : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  {L : LineCocycle E M ι} {s : (L.power (2 : ℕ)).sections}
  {hn : 0 < (2 : ℕ)} {hs : ∀ x, s.val x ≠ 0}

example : ∃ σ : L.Root s hn hs → L.Root s hn hs, IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ σ ∧
      Involutive σ ∧ (∀ x, σ x ≠ x) ∧ ∀ x y, x.base = y.base ↔ x = y ∨ σ x = y :=
  Root.exists_pair_involution

end

end

section
open LineCocycle Function
open scoped RiemannSphere ENat
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι μ : Type*} {L : LineCocycle E M ι} {H : LineCocycle E M μ}

example (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    {s : L.sections} (hs : Dense {x | s.val x ≠ 0}) (hd : H.intersectionNumber d L = 1) :
    L.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} :=
  reduced_irreducible_of_degree_one hp hs hd

example {s : L.sections} (hr : L.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0})
    (hd : H.intersectionNumber d L = 1) :
    finrank ℂ (moduleCohomology (divisorModule s H) 0) ≤ 2 ∧
      (1 < finrank ℂ (moduleCohomology (divisorModule s H) 0) → arithmeticGenus s = 0) :=
  hr.finrank_of_irreducible_degree_one hi hd

variable (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (hu : H.intersectionNumber d H = 1) (hk : (canonicalLine E M).intersectionNumber d H < 0)

example {κ : Type*} (L : LineCocycle E M ι) (A : LineCocycle E M κ) :
    L.intersectionNumber d A =
      H.intersectionNumber d L * H.intersectionNumber d A :=
  intersectionNumber_eq_product_of_square_one hu h L A

example (hl : 0 ≤ H.intersectionNumber d L) :
    2 + H.intersectionNumber d L *
        (H.intersectionNumber d L - (canonicalLine E M).intersectionNumber d H) ≤
      2 * (finrank ℂ L.sections : ℤ) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  section_bound_of_rank_one_or_excess ha hq h hu hk hl

example (hl : H.intersectionNumber d L = 0) :
    L.IsTrivial ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  isTrivial_of_rank_one_degree_zero_or_excess ha hq h hu hk hl

example : Nonempty (L.Iso (H.power (H.intersectionNumber d L))) ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  iso_power_of_rank_one_or_excess ha hq h hu hk L

example : Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∨ ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  picard_bijective_of_rank_one_or_excess ha hq h hu hk

example {s : H.sections} (hs : s ≠ 0) :
    H.IsReducedSection s {x | s.val x = 0} ∧
      IsIrreducibleAnalyticSubset E {x | s.val x = 0} ∧
      0 ≤ arithmeticGenus s ∧
      2 * arithmeticGenus s = 3 + (canonicalLine E M).intersectionNumber d H :=
  member_of_square_one_of_rank_one h hu hk hs

example {s : H.sections} (hs : s ≠ 0) :
    finrank ℂ H.sections ≤ 3 ∧
      (2 < finrank ℂ H.sections → arithmeticGenus s = 0) :=
  finrank_le_three_of_square_one h hu hk hs

example :
    (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
      ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0})) ∨
      ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  generator_cases_of_rank_one_or_excess h hu hk ha hq

example :
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso
      (H.power ((canonicalLine E M).intersectionNumber d H))) ∧
        (((canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧ ∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∨
          ((canonicalLine E M).intersectionNumber d H = -3 ∧
        finrank ℂ H.sections = 3 ∧ ∀ s : H.sections, s ≠ 0 →
          ∃ i : RiemannSphere → M, IsEmbeddedRationalCurve E i ∧ range i = {x | s.val x = 0}))) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rank_one_generator_cases_or_obstruction ha h

end

section
open LineCocycle Function
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)

example (hd : DividesSection s t) : ∃ c : ℂ, t = c • s :=
  hd.exists_smul_of_compact

example (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) :
    ∃ x, commonZeros s t = {x} ∧
      Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  exists_unique_transverse_of_degree_one hu hp hs ht

example {x : M} (hx : s.val x ≠ 0) (v : E) :
    sectionDifferential (t - (t.val x / s.val x) • s) x v =
      s.val x * modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x v :=
  sectionDifferential_centered_ratio t s hx v

example (hs : s ≠ 0) (ht : ∀ c : ℂ, t ≠ c • s) {x : M}
    (hxs : s.val x = 0) (hxt : t.val x = 0)
    {u : H.sections} (hxu : u.val x = 0) :
    ∃ a b : ℂ, u = a • s + b • t :=
  exists_linear_combination_of_common_zero hu hp hs ht hxs hxt hxu

example (h : finrank ℂ H.sections = 2) :
    ∃! x : M, ∀ s : H.sections, s.val x = 0 :=
  existsUnique_basePoint_of_finrank_two hu hp h

example (h : finrank ℂ H.sections = 3) :
    ∀ x : M, ∃ s : H.sections, s.val x ≠ 0 :=
  basePointFree_of_finrank_three hu hp h

variable (b : Basis (Fin 3) ℂ H.sections) {i j k : Fin 3}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)

example (x : M) : (fun j ↦ (b j).val x) ≠ 0 :=
  basis_values_ne_zero hu hp b x

example (a z : ℂ) :
    ∃! x : M, (b j).val x = a * (b i).val x ∧ (b k).val x = z * (b i).val x :=
  existsUnique_affine_equations hu hp b hij hik hjk a z

example {x : M} (hx : (b i).val x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞
      (fun y ↦ ((b j).val y / (b i).val y,(b k).val y / (b i).val y)) x :=
  isLocalDiffeomorphAt_section_ratios hu hp b hij hik hjk hx

end

section
open Projectivization ProjectivePlane
open scoped ProjectivePlane
variable (i j : Fin 3) (v w : Fin 3 → ℂ) (hv : v ≠ 0) (hw : w ≠ 0)
  (z : ℂ × ℂ) (p : ProjectivePlane)

example : mk ℂ v hv = mk ℂ w hw ↔ ∀ k l, v k * w l = v l * w k :=
  mk_eq_iff_cross v hv w hw

example : mk ℂ v hv ∈ (affine i).source ↔ v i ≠ 0 :=
  mem_affine_source i v hv

example : affine i (mk ℂ v hv) = (v (i.succAbove 0) / v i,v (i.succAbove 1) / v i) :=
  affine_mk i v hv

example : affine j ((affine i).symm z) = ratios j (normalized i z) :=
  affine_change i j z

example (h : p ∈ (affine i).source) :
    IsLocalDiffeomorphAt 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i) p :=
  isLocalDiffeomorphAt_affine i h

example : IsLocalDiffeomorph 𝓘(ℂ,ℂ × ℂ) 𝓘(ℂ,ℂ × ℂ) ∞ (affine i).symm :=
  isLocalDiffeomorph_affine_symm i

example : IsCompactComplexSurface (ℂ × ℂ) ProjectivePlane :=
  ProjectivePlane.surface

example : IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ ProjectivePlane := inferInstance

end

section
open Function LineCocycle ProjectivePlane
open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι}

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (b : Basis (Fin 3) ℂ H.sections)


example (i : Fin 3) : BijOn (fun x ↦ ProjectivePlane.ratios i (fun j ↦ (b j).val x))
      {x | (b i).val x ≠ 0} univ :=
  bijOn_sectionRatios hu hp b i

example : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  contMDiff_threeSectionMap b (basis_values_ne_zero hu hp b)

example : Bijective (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  bijective_threeSectionMap hu hp b

example : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b (basis_values_ne_zero hu hp b)) :=
  isLocalDiffeomorph_threeSectionMap hu hp b

example : M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane :=
  planeEquiv hu hp b

example (i : Fin 3) (z : ℂ × ℂ) :
    let x := (planeEquiv hu hp b).symm ((affine i).symm z)
    (b i).val x ≠ 0 ∧ ratios i (fun j ↦ (b j).val x) = z :=
  planeEquiv_symm_affine hu hp b i z

example (h : finrank ℂ H.sections = 3) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) :=
  nonempty_planeEquiv_of_square_one hu hp h

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B))) :
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso (H.power (-1))) ∧
        (canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧
        (∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∧
        (∃! x : M, ∀ s : H.sections, s.val x = 0)) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  plane_or_anticanonical_pencil_of_rank_one ha h

example (hm : IsMinimalSurface E M)
    (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    ((0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)) ∧
      (firstBettiNumber M = 0 ∧ bettiNumber M 2 = 1 ∧
      finrank ℂ (holomorphicCohomology E M 1) = 0 ∧
      Subsingleton (holomorphicCohomology E M 2) ∧
      kodairaDimension E M = ⊥) ∧
      ∃ H : LineCocycle E M M, H.intersectionNumber d H = 1 ∧
        (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine) ∧
        Bijective (fun n : ℤ ↦ H.picardClass ^ n) ∧
        Nonempty ((canonicalLine E M).Iso (H.power (-1))) ∧
        (canonicalLine E M).intersectionNumber d H = -1 ∧
        finrank ℂ H.sections = 2 ∧
        (∀ s : H.sections, s ≠ 0 → arithmeticGenus s = 1) ∧
        (∃! x : M, ∀ s : H.sections, s.val x = 0)) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_plane_or_pencil hm hn

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  (e : E ≃L[ℂ] ℂ × ℂ)
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2)

example (a : M) (hz : commonZeros s t = {a})
    (hi : Function.Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    H.multiplicityAt s a = 1 ∧ H.multiplicityAt t a = 1 :=
  multiplicities_of_simple_basePoint e a hz hi

example (a : M) (hz : commonZeros s t = {a})
    (hi : Function.Injective ((sectionDifferential s a).prod (sectionDifferential t a))) :
    ∃ u v : (transformLine e a H 1).sections, commonZeros u v = ∅ ∧
      (∀ x, u.val x * (exceptionalSection e a).val x = s.val (blowdown e a x)) ∧
      (∀ x, v.val x * (exceptionalSection e a).val x = t.val (blowdown e a x)) :=
  exists_free_transform_of_simple_basePoint e a hu hz hi

example (a : M) (hr : H.IsReducedSection s {x | s.val x = 0})
    (hi : IsIrreducibleAnalyticSubset E {x | s.val x = 0}) :
    IsIrreducibleAnalyticSubset E (strictTransformSet e a {x | s.val x = 0}) :=
  irreducible_strictTransformSet e a hr hi

example :
    ∃ (a : M) (s t : H.sections) (D : PencilResolution e a s t),
      s ≠ 0 ∧ (∀ c : ℂ, t ≠ c • s) ∧ commonZeros s t = {a} ∧
      IsEllipticFibration E D.projection ∧
      (∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a)) ∧
      ∀ b : RiemannSphere, IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) ∧
        ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fiberDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) ∧
        arithmeticGenus (fiberDivisorSection D.holomorphic b) = 1 :=
  exists_resolved_elliptic_pencil e hu hk hp h₂

variable {a : M} (D : PencilResolution e a s t) (b : RiemannSphere)

example :
    ∃ j : RiemannSphere → PointBlowup e a, ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ j ∧
      D.projection ∘ j = id ∧ range j = range (exceptional e a) :=
  D.exists_exceptional_section

example :
    ∃ (u : H.sections) (w : (transformLine e a H 1).sections),
      u ≠ 0 ∧ w ≠ 0 ∧ u.val a = 0 ∧
      (∀ x, w.val x * (exceptionalSection e a).val x = u.val (blowdown e a x)) ∧
      {x | w.val x = 0} = D.projection ⁻¹' {b} ∧
      D.projection ⁻¹' {b} = strictTransformSet e a {x | u.val x = 0} :=
  D.exists_strict_member b

example :
    Nonempty ((transformLine e a H 1).Iso ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic)) :=
  D.fiberLineIso b

example :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).intersectionNumber (finrank_eq_two e)
      (exceptionalLine e a) = 1 :=
  D.intersection_fiber_exceptional b

example : IsIrreducibleAnalyticSubset E (D.projection ⁻¹' {b}) :=
  D.irreducible_fiber hu hp b

example :
    ((CurveDivisor.line (CurveDivisor.point b)).pullback D.holomorphic).IsReducedSection
      (fiberDivisorSection D.holomorphic b) (D.projection ⁻¹' {b}) :=
  D.reduced_fiber hu hp b

example : IsEllipticFibration E D.projection :=
  D.elliptic hu hp hk

end

section
open LineCocycle PointBlowup holomorphicGerms
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [CompactSpace B] [T2Space B] [ConnectedSpace B]

example {ι : Type*} {L : LineCocycle ℂ B ι} {s t : L.sections} {b : B}
    (hg : curveGenus B ≠ 0) (hd : L.degree = 2)
    (hs : s.val b = 0) (ht : t.val b = 0) (hn : s ≠ 0) :
    ∃ c : ℂ, c • s = t :=
  exists_smul_of_degree_two_vanishing hg hd hs ht hn

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)

example {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)
    (hg : curveGenus B ≠ 0) (hd : (H.pullback hi).degree = 1)
    (hr : H.IsReducedSection s (range i)) (hz : ∀ v : (H.power 2).sections, v.val a = 0)
    (hi' : a ∈ range i) :
    finrank ℂ (H.power 2).sections ≤ finrank ℂ H.sections + 1 :=
  hr.finrank_square_le_of_basePoint hi hg hd hi' hz

example (c b : ℂ) : (commonZeros (t - c • s) (u - b • H.powSection s 2)).Finite :=
  finite_commonZeros_with_square hu hp ha hn hv c b

example (c b : ℂ) (x : M) :
    FiniteDimensional ℂ (IntersectionAlgebra (t - c • s) (u - b • H.powSection s 2) x) ∧
      localIntersection (t - c • s) (u - b • H.powSection s 2) x ≤ 2 :=
  localIntersection_with_square_le_two hu hp ha hn hv c b x

example (c b : ℂ) {x : M} (hx : s.val x ≠ 0)
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ t.val y / s.val y - c) x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ u.val y / s.val y ^ 2 - b) x) :
    FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ∧
      finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2 :=
  finrank_ratio_pair_le_two hu hp ha hn hv c b hx hf hg

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)

example (ha : algebraicDimension E M = 2) (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    (h : (0 < canonicalSquare M (finrank_eq_two e) ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber (finrank_eq_two e) C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M (finrank_eq_two e) * A.intersectionNumber (finrank_eq_two e) B =
        (canonicalLine E M).intersectionNumber (finrank_eq_two e) A * (canonicalLine E M).intersectionNumber (finrank_eq_two e) B)))
    (hu : H.intersectionNumber (finrank_eq_two e) H = 1) (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (h₂ : finrank ℂ H.sections = 2) :
    (∃ u : (H.power 2).sections, u.val a ≠ 0) ∨
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  D.exists_nonvanishing_square_or_excess ha hq h hu hk hp h₂

end

section
open holomorphicGerms
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {x : M}
variable [IsManifold 𝓘(ℂ,E) ∞ M]
variable {f g : M → ℂ}
variable (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hf0 : f x = 0) (hg0 : g x = 0)
  [FiniteDimensional ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg})]
  (h : finrank ℂ (↥(holomorphicGerms E x) ⧸ Ideal.span {ofFun hf,ofFun hg}) ≤ 2)
variable [FiniteDimensional ℂ E] (e : E ≃L[ℂ] ℂ × ℂ) (k : Basis (Fin 2) ℂ E)
  (hz : chartWedge k f g x x = 0)


example :
    modelDifferential E ℂ f x ≠ 0 ∨ modelDifferential E ℂ g x ≠ 0 :=
  differential_ne_zero_of_length_le_two hf hg hf0 hg0 h e

example (hd : modelDifferential E ℂ g x ≠ 0) :
    Function.Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) :=
  injective_jacobian_of_length_le_two hf hg hf0 hg0 h e k hz hd

example (hd : modelDifferential E ℂ f x ≠ 0) :
    Function.Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x)) :=
  injective_jacobian_left_of_length_le_two hf hg hf0 hg0 h e k hz hd

example : Function.Surjective (modelDifferential E ℂ (chartWedge k f g x) x) :=
  surjective_jacobian_of_length_le_two hf hg hf0 hg0 h e k hz

example : chartWedge k f g x x =
    planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) :=
  chartWedge_self k f g x

example {p q : E →ₗ[ℂ] ℂ} : planeWedge k p q ≠ 0 ↔ Function.Injective (p.prod q) :=
  planeWedge_ne_zero_iff k

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections}

example (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) {x : M} (hx : s.val x ≠ 0)
    (hz : chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Function.Surjective (modelDifferential E ℂ (chartWedge k f g x) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Function.Injective ((modelDifferential E ℂ f x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) ∧
      (modelDifferential E ℂ f x = 0 → Function.Injective ((modelDifferential E ℂ g x).prod (modelDifferential E ℂ (chartWedge k f g x) x))) :=
  jacobian_parameters_with_square hu hp ha hn hv k hx hz

end

section
open LineCocycle
variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] {H : LineCocycle E M ι}
  {x : M} {n : ℕ}
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
  (k : Basis (Fin 2) ℂ E) (s t : H.sections) (u : (H.power n).sections)

example (x : M) :
    (weightedJacobian k s t u).val x =
      weightedWedge k n (s.val x) (t.val x) (u.val x)
      (sectionDifferential s x) (sectionDifferential t x) (sectionDifferential u x) :=
  weightedJacobian_apply k s t u x

example : weightedJacobian k t s u = -weightedJacobian k s t u :=
  weightedJacobian_swap k s t u

example (hs : s.val x ≠ 0) :
    (weightedJacobian k s t u).val x =
      s.val x ^ (n + 2) *
      planeWedge k (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x)
        (modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ n) x) :=
  weightedJacobian_ratio k s t u hs

example (hs : s.val x = 0) (ht : t.val x = 0) :
    (weightedJacobian k s t u).val x =
      n * u.val x * planeWedge k (sectionDifferential s x) (sectionDifferential t x) :=
  weightedJacobian_basePoint k s t u hs ht

example (hu : u.val x = 0) :
    (weightedJacobian k s t u).val x =
      planeWedge k (sectionBracket s t x) (sectionDifferential u x) :=
  weightedJacobian_of_third_zero k s t hu

example (hs : s.val x ≠ 0) (hz : (weightedJacobian k s t u).val x = 0) :
    sectionDifferential (weightedJacobian k s t u) x =
      s.val x ^ (n + 2) • modelDifferential E ℂ
        (chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ n) x) x :=
  sectionDifferential_weightedJacobian k s t u hs hz

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}

example (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (ha : a ∈ commonZeros s t) (hn : ∀ c : ℂ, t ≠ c • s) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (hx : s.val x ≠ 0)
    (hz : (weightedJacobian k s t u).val x = 0) :
    let f := fun y ↦ t.val y / s.val y
    let g := fun y ↦ u.val y / s.val y ^ 2
    Function.Surjective (sectionDifferential (weightedJacobian k s t u) x) ∧
      (modelDifferential E ℂ f x ≠ 0 → Function.Injective ((modelDifferential E ℂ f x).prod (sectionDifferential (weightedJacobian k s t u) x))) ∧
      (modelDifferential E ℂ f x = 0 → Function.Injective ((modelDifferential E ℂ g x).prod (sectionDifferential (weightedJacobian k s t u) x))) :=
  weightedJacobian_parameters hu hp ha hn hv k hx hz

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0) (k : Basis (Fin 2) ℂ E)

example : (weightedJacobian k s t u).val a ≠ 0 :=
  weightedJacobian_ne_at_center hu hp hs hn ha hv k

example : IsDefiningSection (weightedJacobian k s t u) {x | (weightedJacobian k s t u).val x = 0} :=
  isDefiningSection_weightedJacobian hu hp hs hn ha hv k

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) :
    ∃ (e : (H.weightedJacobianLine 2).Iso (H.power 3)) (v : (H.power 3).sections),
      v = e.sectionsEquiv (weightedJacobian k s t u) ∧ v.val a ≠ 0 ∧
      IsDefiningSection v {x | (weightedJacobian k s t u).val x = 0} :=
  exists_ramification_cubic hu hp hs hn ha hv hK k

end

section
open LineCocycle
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}

example (s t : H.sections) :
    ∃ c : ℂ, ∀ x : M, s.val x ≠ 0 → t.val x = c * s.val x →
      Function.Surjective (modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x) :=
  exists_regular_ratio_level s t

example (hx : s.val x ≠ 0) :
    sectionBracket s t x = 0 ↔ modelDifferential E ℂ (fun y ↦ t.val y / s.val y) x = 0 :=
  sectionBracket_zero_iff s t hx

variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (e : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = e.sectionsEquiv (weightedJacobian k s t u))

example : commonZeros v (weightedJacobian k s t v) = {x | x ≠ a ∧ sectionBracket s t x = 0} :=
  commonZeros_cubic_quartic hu hp hs hn ha hv k e he

example : (commonZeros v (weightedJacobian k s t v)).Finite :=
  finite_commonZeros_cubic_quartic hu hp hs hn ha hv k e he

example : {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite :=
  finite_critical_set_of_pencil hu hp hs hn ha hv k e he

example (hk : (canonicalLine E M).intersectionNumber d H = -1)
    (hf : {x | x ≠ a ∧ sectionBracket s t x = 0}.Finite) :
    ∑ x ∈ hf.toFinset, (localIntersection v (weightedJacobian k s t v) x : ℤ) = 12 :=
  sum_localIntersection_critical_set hu hp hs hn ha hv k e he hk hf

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))


example {y : PointBlowup e a} (hy : blowdown e a y = a) :
    modelDifferential E ℂ D.projection y ≠ 0 :=
  D.noncritical_exceptional hy

example {y : PointBlowup e a} :
    modelDifferential E ℂ D.projection y = 0 ↔
      blowdown e a y ≠ a ∧ sectionBracket s t (blowdown e a y) = 0 :=
  D.critical_iff ha

example : Set.BijOn (blowdown e a) {y | modelDifferential E ℂ D.projection y = 0}
    {x | x ≠ a ∧ sectionBracket s t x = 0} :=
  D.bijOn_critical ha

example : {y | modelDifferential E ℂ D.projection y = 0}.Finite :=
  D.finite_critical hu hp hs hn ha hv k i he

example (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hf : {y | modelDifferential E ℂ D.projection y = 0}.Finite) :
    ∑ y ∈ hf.toFinset,
      (localIntersection v (weightedJacobian k s t v) (blowdown e a y) : ℤ) = 12 :=
  D.sum_critical_lengths hu hp hs hn ha hv k i he hk hf

end

section
open LineCocycle
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {ι κ : Type*} {L : LineCocycle E M ι} {K : LineCocycle E M κ}
  {s : L.sections} {t : K.sections} {S : Set M}
  {x : M} {z w : M → ℂ}

example (e : E ≃L[ℂ] ℂ × ℂ)
    (hz : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ z x) (hz₀ : z x = 0)
    (hw : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ w x) (hw₀ : w x = 0)
    (hi : Function.Injective ((modelDifferential E ℂ z x).prod (modelDifferential E ℂ w x)))
    (he : ∀ᶠ y in 𝓝 x, w y = 0 ↔ s.val y = 0)
    (hs : IsDefiningSection s S) (ht : t.val x = 0) (h : IsolatedCommonZeroAt s t x) :
    ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection s t x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, K.coeff t.val (K.indexAt x) y = g (z y) + A y * w y :=
  exists_slice_expansion e hz hz₀ hw hw₀ hi he hs ht h

end

section
open LineCocycle
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
variable {a : M} {u : (H.power 2).sections} {x : M}
variable {v : (H.power 3).sections}
variable (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable (hx : s.val x ≠ 0) (hz : sectionBracket s t x = 0)
variable (e : E ≃L[ℂ] ℂ × ℂ)


example : weightedJacobian (k.reindex (Equiv.swap 0 1)) t s u = weightedJacobian k s t u :=
  weightedJacobian_reindex_swap k s t u

example : ∃ a : M → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ a x ∧ a x ≠ 0 ∧
      (fun y ↦ v.val y / s.val y ^ 3) =ᶠ[𝓝 x]
        fun y ↦ a y * chartWedge k (fun y ↦ t.val y / s.val y) (fun y ↦ u.val y / s.val y ^ 2) x y :=
  exists_cubic_ratio_unit k s t i he hx

example : Function.Injective ((modelDifferential E ℂ (fun y ↦ u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) x).prod
      (modelDifferential E ℂ (fun y ↦ v.val y / s.val y ^ 3) x)) :=
  injective_square_cubic_critical hu hp hn ha hv k i he hx hz

example : ∃ (g : ℂ → ℂ) (A : M → ℂ), AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      analyticOrderAt g 0 = (localIntersection v (weightedJacobian k s t v) x : ℕ∞) ∧
      ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ A x ∧
      ∀ᶠ y in 𝓝 x, (H.weightedJacobianLine 3).coeff (weightedJacobian k s t v).val
        ((H.weightedJacobianLine 3).indexAt x) y =
        g (u.val y / s.val y ^ 2 - u.val x / s.val x ^ 2) + A y * (v.val y / s.val y ^ 3) :=
  exists_quartic_expansion hu hp hs hn ha hv k i he hx hz e

example : HasWedgeForm k (fun y ↦ t.val y / s.val y) x
      (localIntersection v (weightedJacobian k s t v) x) :=
  hasWedgeForm_critical_ratio hu hp hs hn ha hv k i he hx hz e

end

section
open LineCocycle PointBlowup
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))


example {y : PointBlowup e a} (hy : modelDifferential E ℂ D.projection y = 0) :
    ∃ (b : RiemannSphere) (l : Basis (Fin 2) ℂ E),
      D.projection y ∈ (chartAt ℂ b).source ∧
      HasWedgeForm l (curveParameter b ∘ D.projection) y
        (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) :=
  D.exists_wedgeForm_of_critical hu hp hs hn ha hv k i he hy

end

section
open scoped Topology
variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable [FiniteDimensional ℂ E] {x : M} {z w : M → ℂ}
variable {V : ∀ y : M, TangentSpace 𝓘(ℂ,E) y} {m : ℕ}
variable {k : Basis (Fin 2) ℂ E} {f : M → ℂ}

example (p q r : E →ₗ[ℂ] ℂ) :
    planeWedge k q r • p = planeWedge k p r • q - planeWedge k p q • r :=
  planeWedge_reconstruction k p q r

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (p q : E →ₗ[ℂ] ℂ) (a b c d : ℂ)
    (hn : planeWedge k p q ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    Function.Bijective (surfaceVectorFrame e p q a b c d) :=
  bijective_surfaceVectorFrame e p q a b c d k hn hb hc hd

example (h : HasWedgeForm k f x m) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    {d : M → ℂ} (hd : ContinuousAt d x) (hd₀ : d x ≠ 0)
    (hv : (fun y ↦ modelDifferential E E (chartAt E x) y (V y)) =ᶠ[𝓝 x]
      fun y ↦ d y • surfaceVector e (chartDifferential E ℂ f x y)) :
    SurfaceZero V x m :=
  h.surfaceZero e hd hd₀ hv

end

section
open LineCocycle PointBlowup Bundle TauCeti
open scoped Topology TauCeti.ComplexManifold
open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections} {v : (H.power 3).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a}) (hv : u.val a ≠ 0)
    (k : Basis (Fin 2) ℂ E) (i : (H.weightedJacobianLine 2).Iso (H.power 3))
    (he : v = i.sectionsEquiv (weightedJacobian k s t u))

variable {κ : Type*} (R : LineCocycle ℂ RiemannSphere κ)
  (U : ((R.homLine (canonicalLine ℂ RiemannSphere)).pullback D.holomorphic).Hom
    (canonicalLine E (PointBlowup e a)))
  {V : ∀ z : PointBlowup e a, TangentSpace 𝓘(ℂ,E) z}


example {y : PointBlowup e a} (hy : modelDifferential E ℂ D.projection y = 0)
    {j : κ} (hj : D.projection y ∈ R.domain j) (hU : U.val y ≠ 0)
    {c : PointBlowup e a → ℂ} (hc : ContinuousAt c y) (hc₀ : c y ≠ 0)
    (hV : ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    SurfaceZero V y (localIntersection v (weightedJacobian k s t v) (blowdown e a y)) :=
  D.surfaceZero_critical hu hp hs hn ha hv k i he R U hy hj hU hc hc₀ hV

example (hk : (canonicalLine E M).intersectionNumber (finrank_eq_two e) H = -1)
    (hV : Continuous fun y ↦ TotalSpace.mk' E y (V y))
    (hZ : ∀ y, V y = 0 ↔ modelDifferential E ℂ D.projection y = 0)
    (hL : ∀ y, modelDifferential E ℂ D.projection y = 0 →
      ∃ (j : κ) (c : PointBlowup e a → ℂ), D.projection y ∈ R.domain j ∧ U.val y ≠ 0 ∧
        ContinuousAt c y ∧ c y ≠ 0 ∧
        ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector D.holomorphic R U e.toLinearEquiv j z) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 :=
  D.eulerChar_eq_twelve_of_vertical_germs hu hp hs hn ha hv k i he R U hk hV hZ hL

example (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 4 :=
  PointBlowup.eulerChar_eq_four_of_betti e a h₁ h₂

end

section
open scoped Topology
open Bundle
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {x : X} {f : X → ℂ} {U : Set X}

example {V : X → E} :
    Continuous (fun x ↦ TotalSpace.mk' (E := TangentSpace 𝓘(ℂ,E)) E x (V x)) ↔ ∀ x, ContinuousAt (chartVelocity V x) x :=
  continuous_tangent_iff_chartVelocity

example (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : modelDifferential E ℂ f x ≠ 0) (hU : U ∈ 𝓝 x) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ ρ x = 1 ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) :=
  exists_nonnegative_scalar_lift hf hd hU

example {S : Set X} (hS : IsCompact S) (ho : IsOpen U) (hU : S ⊆ U)
    (hf : ∀ x ∈ S, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hd : ∀ x ∈ S, modelDifferential E ℂ f x ≠ 0) :
    ∃ (V : X → E) (ρ : X → ℝ), Continuous ρ ∧ (∀ y ∈ S, 0 < ρ y) ∧
      (∀ y, 0 ≤ ρ y) ∧ (∀ y, ContinuousAt (chartVelocity V y) y) ∧
      (∀ y, modelDifferential E ℂ f y (V y) = ρ y) ∧
      (∀ y, ρ y = 0 → V y = 0) ∧ (∀ y ∉ U, ∀ᶠ z in 𝓝 y, V z = 0) :=
  exists_positive_scalar_lift hS ho hU hf hd

end

section
open scoped Topology
variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [FiniteDimensional ℂ E]
  {B : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) {b : B}

example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (e : E ≃ₗ[ℂ] F × ℂ) (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    ∃ W : X → E, (∀ x, ContinuousAt (chartVelocity W x) x) ∧
      (∀ x, p x = b → W x ≠ 0) ∧ (∀ x, modelDifferential E ℂ p x (W x) = 0 → W x = 0) ∧
      ∀ x, modelDifferential E ℂ p x = 0 → ∀ᶠ y in 𝓝 x, W y = 0 :=
  exists_transverse_field_of_regular_fiber hp e hr

end

section
open LineCocycle Bundle
open scoped Topology
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [FiniteDimensional ℂ E] {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (s : B → ℂ)
  [CompactSpace X] [T2Space X] [T2Space B]

example (x : X) : modelDifferential E ℂ p x (weightedVerticalField hp R U e s x) = 0 :=
  modelDifferential_weightedVerticalField hp R U e s x

example (x : X) (hu : U.val x ≠ 0) :
    weightedVerticalField hp R U e s x = 0 ↔ s (p x) = 0 ∨ modelDifferential E ℂ p x = 0 :=
  weightedVerticalField_eq_zero_iff hp R U e s hu

example {b : B} (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0)
    (hs : ∀ i, ContinuousOn (R.coeff s i) (R.domain i)) (hb : ∀ x, s x = 0 → x = b) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : κ) (c : X → ℂ), p y ∈ R.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp R U e i z :=
  exists_field_with_vertical_germs hp R U e s hr hU hs hb

end

section
open LineCocycle Bundle
open scoped Topology
open RiemannSphere
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] {p : X → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (U : (((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback hp).Hom
    (canonicalLine E X))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) [CompactSpace X] [T2Space X]

example (b : RiemannSphere) :
    ∃ s : RiemannSphere → ℂ,
      (∀ i, ContinuousOn ((hyperplane.power (-1)).coeff s i) (hyperplane.domain i)) ∧
      ∀ x, s x = 0 ↔ x = b :=
  exists_continuous_dual_point b

example {b : RiemannSphere}
    (hr : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hU : ∀ x, U.val x ≠ 0) :
    ∃ V : ∀ x : X, TangentSpace 𝓘(ℂ,E) x,
      (Continuous fun x ↦ TotalSpace.mk' E x (V x)) ∧
      (∀ x, V x = 0 ↔ modelDifferential E ℂ p x = 0) ∧
      ∀ y, modelDifferential E ℂ p y = 0 →
        ∃ (i : RiemannSphere) (c : X → ℂ), p y ∈ hyperplane.domain i ∧ U.val y ≠ 0 ∧ ContinuousAt c y ∧
          c y ≠ 0 ∧ ∀ᶠ z in 𝓝 y, (V z : E) = c z • verticalVector hp (hyperplane.power (-1)) U e i z :=
  exists_sphere_field_with_vertical_germs hp U e hr hU

end

section
open PointBlowup LineCocycle TauCeti Module
open scoped TauCeti.ComplexManifold
open Singular

open RiemannSphere
open scoped RiemannSphere

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {ι : Type*} {H : LineCocycle E M ι} {s t : H.sections}
  {e : E ≃L[ℂ] ℂ × ℂ} {a : M}
variable (D : PencilResolution e a s t)
variable {u : (H.power 2).sections}
variable (hu : H.intersectionNumber (finrank_eq_two e) H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber (finrank_eq_two e) C.reducedLine)
    (hs : s ≠ 0) (hn : ∀ c : ℂ, t ≠ c • s)
    (ha : commonZeros s t = {a})

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) :
    Nonempty ((((hyperplane.power (-1)).homLine (canonicalLine ℂ RiemannSphere)).pullback
      D.holomorphic).Iso (canonicalLine E (PointBlowup e a))) :=
  D.verticalCanonicalIso hK

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hv : u.val a ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (PointBlowup e a)
    eulerChar (PointBlowup e a) = 12 :=
  D.eulerChar_eq_twelve hu hp hs hn ha hK hv

example (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1))))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (w : (H.power 2).sections) : w.val a = 0 :=
  D.square_vanishes_at_base_of_betti hu hp hs hn ha hK h₁ h₂ w

end

section
open LineCocycle Module
open scoped ENat RiemannSphere ProjectivePlane

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
variable [ConnectedSpace M]
variable {d : finrank ℂ E = 2}

example (ha : algebraicDimension E M = 2)
    (h : (0 < canonicalSquare M d ∧
    (∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S →
      (canonicalLine E M).intersectionNumber d C.reducedLine < 0) ∧
    (∀ A B : LineCocycle E M M,
      canonicalSquare M d * A.intersectionNumber d B =
        (canonicalLine E M).intersectionNumber d A * (canonicalLine E M).intersectionNumber d B)))
    (h₁ : firstBettiNumber M = 0) (h₂ : bettiNumber M 2 = 1)
    (hq : finrank ℂ (holomorphicCohomology E M 1) = 0)
    {ι : Type*} {H : LineCocycle E M ι} (hu : H.intersectionNumber d H = 1)
    (hp : ∀ ⦃S : Set M⦄ (C : IsAnalyticHypersurface E S),
      IsIrreducibleAnalyticSubset E S → 0 < H.intersectionNumber d C.reducedLine)
    (hK : Nonempty ((canonicalLine E M).Iso (H.power (-1)))) (hf : finrank ℂ H.sections = 2) :
    ∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2) :=
  PointBlowup.line_excess_of_anticanonical_pencil ha h h₁ h₂ hq hu hp hK hf

example (hm : IsMinimalSurface E M) (hn : ¬ (canonicalLine E M).IsNefOnCurves d) :
    (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨
    firstBettiNumber M + 1 < ((2 * finrank ℂ (holomorphicCohomology E M 1) : ℕ) : ℕ∞) ∨
    (∃ J : LineCocycle E M M, finrank ℂ (J.homLine (canonicalLine E M)).sections <
      finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M M) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
      finrank ℂ (J.cohomology 2) :=
  rational_bundle_or_plane_or_obstruction hm hn

end

section

open CategoryTheory Opposite TopologicalSpace ANNSComparison
open ANNS.ChapterII ANNS.ChapterIII.ComplexGeometry AnalyticGeometry.CartanSerre

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
variable {ι : Type*} (L : LineCocycle E X ι)

example : (coordinateAtlas E X e).Pure n :=
  ANNSComparison.pure E X e

example (f : X → ℂ) (h : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ f) (x : X) :
    (coordinateAtlas E X e).Good f x :=
  (good_iff E X e f x).mpr (h x)

example (U : Opens X) (s : (coordinateAtlas E X e).Ring U) (x : U) :
    (functionsEquiv E X e U s).val x = s.val x := rfl

example (z : ℂ) :
    (structureIso E X e).hom.hom.app (op ⊤) ((coordinateAtlas E X e).object.scalar z) =
      (show (holomorphicStructureSheaf E X).obj.obj (op ⊤) from
        (⟨fun _ ↦ z, contMDiff_const⟩ : HolomorphicFunction E (⊤ : Opens X))) :=
  constants E X e z

example : (SheafOfModules.toSheaf _).obj (changeBase E X e N) = additiveSheaf N :=
  underlying E X e N

example (q : ℕ) :
    let _ := scalarModule (changeBase E X e N) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (changeBase E X e N) ≃ₗ[ℂ] moduleCohomology N q :=
  derivedEquiv E X e N q

example (q : ℕ) (z : ℂ) (x : moduleCohomology N q) :
    (derivedEquiv E X e N q) ((derivedEquiv E X e N q).symm (z • x)) = z • x :=
  (derivedEquiv E X e N q).apply_symm_apply _

example (i : ι) :
    SheafOfModules.unit ((coordinateAtlas E X e).scalarSheaf.over (L.domain i)) ≅
      (changeBase E X e L.moduleSheaf).over (L.domain i) :=
  localModuleIso E X e L i

example : changeBase E X e L.moduleSheaf ≅ (bundle E X e L).sheaf :=
  bundleIso E X e L

example (q : ℕ) :
    let _ := scalarModule (changeBase E X e L.moduleSheaf) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (changeBase E X e L.moduleSheaf) ≃ₗ[ℂ] L.cohomology q :=
  lineComparison E X e L q

-- In the reciprocal coordinate w = 1/z the derivative dz/dw is -z².
open RiemannSphere in
example (c : ℂ ≃L[ℂ] (Fin 1 → ℂ)) {z : ℂ} (hz : z ≠ 0) :
    ((Tangent.bundle (ANNSComparison.pure ℂ RiemannSphere c)).data.transition
      (↑z : RiemannSphere) infinity (↑z : RiemannSphere)).val.det = -(z ^ 2) := by
  refine (ANNSComparison.tangent_det ℂ RiemannSphere c ↑z infinity ↑z
    (mem_chart_source ℂ _) ?_).trans (transition_infinity z hz)
  simp [hz]

example : Tangent.omega (ANNSComparison.pure E X e) n ≅
    changeBase E X e (canonicalLine E X).moduleSheaf :=
  canonicalIso E X e

example {κ : Type*} (K : LineCocycle E X κ) :
    changeBase E X e (L.homLine K).moduleSheaf ≅
      Ringed.InternalHom.homSheaf (X := (coordinateAtlas E X e).object.space.toRingedSpace)
        (changeBase E X e L.moduleSheaf) (changeBase E X e K.moduleSheaf) :=
  SheafMatch.iso E X e L K

example (q : ℕ) :
    let _ := scalarModule (DualSheaf E X e L) (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj (DualSheaf E X e L) ≃ₗ[ℂ]
      (L.homLine (canonicalLine E X)).cohomology q :=
  dualComparison E X e L q

example (s : (L.homLine (canonicalLine E X)).sections) :
    ∃ c, dualZero E X e L c = s :=
  (dualZero E X e L).surjective s

example {r : ℕ} (hf : HasFrames E X N r) :
    changeBase E X e N ≅ (framedBundle E X e N hf).sheaf :=
  framedBundleIso E X e N hf

example {r : ℕ} (hf : HasFrames E X N r) (q : ℕ) :
    let F : SheafOfModules.{0} (coordinateAtlas E X e).scalarSheaf := (framedBundle E X e N hf).sheaf
    let _ := scalarModule F (coordinateAtlas E X e).object.scalar q
    (Underlying.D _ q).obj F ≃ₗ[ℂ] moduleCohomology N q :=
  cohomologyViaFrames E X e N hf q

end

section
open scoped Topology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {f g : X → ℂ}
  (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ g)
  (hfg : ∀ (y : X) (v w : E),
    modelDifferential E ℂ f y v * modelDifferential E ℂ g y w =
    modelDifferential E ℂ f y w * modelDifferential E ℂ g y v)
  (ho : IsOpenMap f)
variable [SecondCountableTopology X]

example {x : X} (hx : Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x)) :
    ∃ a : ℂ → ℂ, AnalyticAt ℂ a (g x) ∧ f =ᶠ[𝓝 x] a ∘ g :=
  exists_scalar_factor_of_cross e hf hg hfg hx

example (c : ℂ) : (g '' (f ⁻¹' {c})).Countable :=
  countable_image_fiber_of_cross e hf hg hfg ho c

example {S : Set X} (hc : IsPreconnected S) {x y : X}
    (hx : x ∈ S) (hy : y ∈ S) (h : ∀ z ∈ S, f z = f x) : g y = g x :=
  eqOn_fiber_of_cross e hf hg hfg ho hc hx hy h

end

section
open FiberComponentSpace TopologicalSpace
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [TopologicalSpace B] [T3Space B]
  {p : X → B} (hp : Continuous p)
  (hs : ∀ x : X, ∃ D : ScalarSlice E p, x ∈ D.domain)

example (D : ScalarSlice E p) (x : D.domain) :
    LocallyConnectedSpace ↥(p ⁻¹' {p x.val}) :=
  D.locallyConnectedSpace x

example (D : ScalarSlice E p) (x : D.domain) :
    ∃ (W : Opens X) (i : W ≤ D.domain) (V : Opens ℂ) (q : W → V),
      x.val ∈ W ∧ (∀ y z, y ∈ W → p z = p y → z ∈ W) ∧
      (∀ y, (q y).val = D.coord (Set.inclusion i y)) ∧
      ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧ IsOpenMap q ∧ IsProperMap q :=
  D.exists_proper_slice hp.isProperMap x

example :
    T2Space (FiberComponentSpace p) ∧ IsOpenMap (project p) ∧
      ∃ _ : ChartedSpace ℂ (FiberComponentSpace p),
        IsManifold 𝓘(ℂ) ∞ (FiberComponentSpace p) ∧
        ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (project p) :=
  exists_atlas_of_scalar_slices hp hs

end

section
open Module Function
open scoped Topology

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]

example : Continuous D.periodMap := D.continuous_periodMap

example {v : X → J → ℂ} {x : X} (hv : ContinuousAt v x)
    (he : ∀ᶠ y in 𝓝 x, translationProjection L (v y) = D.periodMap y) (j : J) :
    (D.forms j).val x = mvfderiv 𝓘(ℂ,E) (fun y ↦ v y j) x :=
  D.differential_coord hv he j

example : Injective (holomorphicOneForms.curveSection C) :=
  holomorphicOneForms.injective_curveSection

example (A : LatticePrimitives ℂ C L) {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q)
    (he : A.periodMap ∘ q = D.periodMap) (hi : LinearIndependent ℂ D.forms) :
    LinearIndependent ℂ A.forms :=
  D.linearIndependent_of_comp A hq he hi

variable [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]

example (e : E ≃ₗ[ℂ] ℂ × ℂ) {i : J} (hi : D.forms i ≠ 0)
    (hc : ∀ j x v w, (D.forms i).val x v * (D.forms j).val x w =
      (D.forms i).val x w * (D.forms j).val x v) (x : X) :
    ∃ A : FiberComponentSpace.ScalarSlice E D.periodMap, x ∈ A.domain := by
  let := ChartedSpace.secondCountable_of_sigmaCompact E X
  exact D.exists_scalarSlice e hi hc x

example [IsZLattice ℝ L] [Nonempty J] (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0)
    (hi : LinearIndependent ℂ D.forms) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms :=
  D.exists_period_curve_of_vanishing d hP hi

example (d : finrank ℂ E = 2) (hP : plurigenus E X 1 = 0)
    {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (hpos : 0 < q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      q ≤ curveGenus C :=
  exists_curve_of_full_periods_of_plurigenus_one_eq_zero d hP hq hpos hb

end

section
open Module Function LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)

example :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      0 < finrank ℂ (holomorphicCohomology E X 1) ∧ finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_positive_genus_image_or_obstruction ha h hk

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ c, IsConnected (p ⁻¹' {c}))

example (hpos : 0 < finrank ℂ (holomorphicCohomology E X 1))
    (hl : finrank ℂ (holomorphicCohomology E X 1) ≤ curveGenus C) :
    (curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  curve_image_numbers_or_excess ha h hk hp hs hc hpos hl

example :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p),
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧
      curveGenus C = 1 ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧
      firstBettiNumber X = 2 ∧ canonicalSquare X d = 0 ∧
      finrank ℂ (holomorphicCohomology E X 2) = 0 ∧ structureEulerChar E X = 0 ∧
      (∀ b, 2 ≤ arithmeticGenus (fiberDivisorSection hp b)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (b : C) (hr : ∀ x, p x = b →
        Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)), 2 ≤ (regularFiberAtlas e hp b hr).genus) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_genus_one_base_or_obstruction ha h hk

end

section
open Function Module CurveDivisor LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [PreconnectedSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  {ι ν I : Type*} {κ : Type} [Fintype I] {L : LineCocycle E X ι} (A : LineCocycle ℂ B κ)
  {s : I → L.sections} (hi : LinearIndependent ℂ s)
  {H : LineCocycle ℂ B ν} {t : ((H.pullback hp).tensor L).sections}
  (h : ∀ b, ∀ u : L.sections, DividesSection (fiberDivisorSection hp b) u → u = 0)
  {u : H.sections} (hu : u ≠ 0) (hH : finrank ℂ H.sections = 1)
  (ht : ∀ v : L.sections, (H.pullback hp).tensorSections L (H.pullbackSections hp u) v ≠ t)
variable (w : I → (A.tensor H).sections) (a : A.sections)

example : relationMap hp A s t (w,a) = 0 ↔
    ∀ x, ∑ i, (w i).val (p x) * (s i).val x = a.val (p x) * t.val x :=
  relationMap_eq_zero_iff hp A s t w a

example (he : relationMap hp A s t (w,a) = 0) {b : B} (hb : a.val b = 0) :
    ∀ i, (w i).val b = 0 :=
  coefficients_zero_of_relation hp hs hi h he hb

example (he : relationMap hp A s t (w,a) = 0) (ha : a ≠ 0) {b : B} (hb : a.val b = 0) :
    ∃ (κ' : Type) (A' : LineCocycle ℂ B κ') (w' : I → (A'.tensor H).sections) (a' : A'.sections),
      A'.degree = A.degree - 1 ∧ a' ≠ 0 ∧ relationMap hp A' s t (w',a') = 0 :=
  exists_smaller_relation hp hs hi h he ha hb

example : Function.Injective (relationMap hp A s t) :=
  injective_relationMap hp hs hi h hu hH ht A

example :
    Fintype.card I * finrank ℂ (A.tensor H).sections + finrank ℂ A.sections ≤
      finrank ℂ (((A.tensor H).pullback hp).tensor L).sections :=
  finrank_twisted_lower_of_independent hp hs hi h hu hH ht A

example (hg : curveGenus B = 1) (hh : H.degree = 1) (n : ℕ) (hn : 0 < n) :
    (n + 1) * Fintype.card I + n ≤
      finrank ℂ ((((H.power n).tensor H).pullback hp).tensor L).sections :=
  finrank_twisted_lower_of_genus_one hp hs hi h hu ht hg hh n hn

end

section
open Function Module LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E]
  [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [PreconnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [ConnectedSpace B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  (hs : Surjective p) (b : B) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hr : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  {ι : Type*} (L : LineCocycle E X ι)
  (hv : finrank ℂ ((((line (point b)).pullback hp).homLine L).cohomology 1) = 0)
  (hg : curveGenus B = 1)

example (n : ℕ) :
    finrank ℂ ((((line (point b)).power n).pullback hp).tensor L).sections ≤
      (n + 1) * finrank ℂ L.sections :=
  finrank_twist_power_point_le hp hs b e hr L hv n

example {t : (((line (point b)).pullback hp).tensor L).sections}
    (ht : ∀ v : L.sections, ((line (point b)).pullback hp).tensorSections L (fiberDivisorSection hp b) v ≠ t) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fiberDivisorSection hp c) u :=
  exists_divisible_by_fiber_of_extra hp hs b e hr L hv hg ht

example {c : B} (hc : c ≠ b)
    (hu : 0 < finrank ℂ (((line (point c)).pullback hp).homLine (((line (point b)).pullback hp).tensor L)).sections) :
    ∃ (c : B) (u : L.sections), u ≠ 0 ∧ DividesSection (fiberDivisorSection hp c) u :=
  exists_divisible_by_fiber_of_move hp hs b e hr L hv hg hc hu

example (J : LineCocycle E X ι) (hJ : finrank ℂ (J.cohomology 1) = 0)
    (hm : ∀ A : LineCocycle ℂ B (B × B × B), A.degree = 1 →
      0 < finrank ℂ ((A.pullback hp).tensor J).sections) :
    ∃ (c : B) (s : ((((line (point c)).homLine (line (point b))).pullback hp).tensor J).sections),
      s ≠ 0 :=
  exists_point_difference_twist hp hs b e hr J hJ hg hm

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

example {m : ℕ} (hm : 2 ≤ m) :
    finrank ℂ (((canonicalLine E X).power m).cohomology 1) = 0 ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  first_canonical_power_zero_or_excess ha h hk hp hs hz hq hm

example {m : ℕ} (hm : 0 < m) {κ : Type*} {A : LineCocycle ℂ C κ} (hA : 0 < A.degree) :
    0 < finrank ℂ ((A.pullback hp).tensor ((canonicalLine E X).power m)).sections ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  positive_twist_sections_or_excess ha h hk hp hs hz hq hm hA

example (hg : curveGenus C = 1) {m : ℕ} (hm : 2 ≤ m) :
    (∃ (P : LineCocycle ℂ C (C × C)), P.degree = 0 ∧
      ∃ s : ((P.pullback hp).tensor ((canonicalLine E X).power m)).sections, s ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  degree_zero_twist_or_excess ha h hk hp hs hz hq hg hm

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}
  (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R) (ht : t ≠ 0)

example :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      ∃ (j : Type) (A : LineCocycle E X j) (v : A.sections), (∃ x ∈ S, v.val x ≠ 0) ∧
        L.picardClass = R.picardClass ^ k * A.picardClass :=
  hr.exists_strip_component hf hfr ht

example :
    ∃ k : ℕ, (k : ℤ) ≤ F.intersectionNumber d L ∧
      ((∀ x ∈ S, t.val x = 0) → 0 < k) ∧
      (k : ℤ) * R.intersectionNumber d R ≤ L.intersectionNumber d R ∧
      ((k : ℤ) * R.intersectionNumber d R = L.intersectionNumber d R →
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k) :=
  hr.exists_restriction_power Y hf hfr ht

example (hg : 1 ≤ curveGenus Y.Source) (hz : ∀ x ∈ S, t.val x = 0)
    (hk : (canonicalLine E X).intersectionNumber d R = 0)
    (hl : L.intersectionNumber d R = 0) :
    R.intersectionNumber d R = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧ (k : ℤ) ≤ F.intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ k :=
  hr.genus_one_of_zero_intersections Y hg hf hfr ht hz hk hl

example (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S) :
    ((canonicalLine E X).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass⁻¹ :=
  hr.canonical_restriction_of_genus_one d Y hg hs

variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [T2Space C] [ConnectedSpace C] [Nontrivial C]
  {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : C)

example (hs : Surjective (p ∘ Y.map)) :
    0 < ((line (point b)).pullback hp).intersectionNumber d R :=
  hr.intersection_pos_of_horizontal hp b d Y hs

example (hg : 1 ≤ curveGenus C)
    (hfl : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
    (hn : (canonicalLine E X).IsNefOnCurves d)
    (hl : (canonicalLine E X).intersectionNumber d L = 0)
    (ho : ∀ A : LineCocycle E X X, (canonicalLine E X).intersectionNumber d A = 0 →
      L.intersectionNumber d A = 0) :
    ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      Surjective (p ∘ Y.map) ∧
      0 < ((line (point b)).pullback hp).intersectionNumber d D.reducedLine ∧
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      ∃ k : ℕ, 0 < k ∧
        (k : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
        (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ k :=
  exists_horizontal_elliptic_component hp b hg hfl hn hl ho ht

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {J : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)

example :
    finrank ℂ (J.pullback Y.holomorphic).sections ≤
      finrank ℂ J.sections + finrank ℂ ((R.homLine J).cohomology 1) :=
  hr.finrank_pullback_le d Y hs J

example (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hpos : F.intersectionNumber d (canonicalLine E X) < F.intersectionNumber d (R.homLine J))
    (he : (canonicalLine E X).intersectionNumber d (R.homLine J) ≤
      (R.homLine J).intersectionNumber d (R.homLine J)) :
    (∃ v : J.sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_section_of_trivial_restriction_or_excess ha hq hf hr Y hs ht hpos he

example (ht : (J.pullback Y.holomorphic).IsTrivial)
    (hfJ : 0 < F.intersectionNumber d J)
    (hkr : (canonicalLine E X).intersectionNumber d R = 0)
    (hkj : (canonicalLine E X).intersectionNumber d J = 0)
    (hrr : R.intersectionNumber d R = 0)
    (hjr : J.intersectionNumber d R = 0) (hjj : J.intersectionNumber d J = 0) :
    (∃ n : ℕ, 0 < n ∧ ∃ v : (J.power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_power_of_trivial_restriction_or_excess ha hq hf hr Y hs ht hfJ hkr hkj hrr hjr hjj

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι : Type} {κ τ : Type*}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ}
  (ha : algebraicDimension E X = 2)
  (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hf : F.IsNefOnCurves d) (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
  (hs : IsSmoothHypersurface ℂ E S)
  (hg : curveGenus Y.Source = 1)
  (hz : canonicalSquare X d = 0) (hk : kodairaDimension E X = ⊥)
  (hfk : 0 < F.intersectionNumber d (canonicalLine E X))
  (hkr : (canonicalLine E X).intersectionNumber d R = 0)
  (hrr : R.intersectionNumber d R = 0)

example :
    (∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  normal_power_ne_one_or_excess ha hq hf hr Y hs hg hz hk hfk hkr hrr

example (hfl : 0 < F.intersectionNumber d L)
    (hkl : (canonicalLine E X).intersectionNumber d L = 0)
    (hlr : L.intersectionNumber d R = 0) (hll : L.intersectionNumber d L = 0)
    {k : ℕ} (he : (L.pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ k) :
    (∃ n : ℕ, 0 < n ∧
      ∃ v : ((L.tensor ((canonicalLine E X).power k)).power n).sections, v ≠ 0) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  exists_shift_power_or_excess ha hq hf hr Y hs hg hz hfk hkr hrr hfl hkl hlr hll he

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2} {ι κ τ : Type}
  {R : LineCocycle E X ι} {s : R.sections} {S : Set X}
  {F : LineCocycle E X κ} {L : LineCocycle E X τ} {t : L.sections}

example (hr : R.IsReducedSection s S) (Y : CompactNormalization E S)
    (hg : curveGenus Y.Source = 1) (hs : IsSmoothHypersurface ℂ E S)
    (hf : F.IsNefOnCurves d) (hfr : 0 < F.intersectionNumber d R)
    (hrr : R.intersectionNumber d R = 0) (hlr : L.intersectionNumber d R = 0)
    (ht : t ≠ 0) (hi : ∀ l : ℕ, 0 < l → (R.pullback Y.holomorphic).picardClass ^ l ≠ 1)
    {k n a : ℕ} (ha : 0 < a)
    (he : (((L.tensor ((canonicalLine E X).power k)).power n).pullback Y.holomorphic).picardClass =
      (R.pullback Y.holomorphic).picardClass ^ a) :
    ∃ j : ℕ, k < j ∧ (j : ℤ) ≤ F.intersectionNumber d L ∧
      (L.pullback Y.holomorphic).picardClass = (R.pullback Y.holomorphic).picardClass ^ j :=
  hr.exists_larger_exponent Y hg hs hf hfr hrr hlr ht hi ha he

end

section
open Function Module LineCocycle CurveDivisor

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : C)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1)
  (hg : 1 ≤ curveGenus C)
  {ι : Type} {L : LineCocycle E X ι} {t : L.sections}
  (hf : 0 < ((line (point b)).pullback hp).intersectionNumber d (canonicalLine E X))
  (hfl : 0 < ((line (point b)).pullback hp).intersectionNumber d L)
  (hkl : (canonicalLine E X).intersectionNumber d L = 0)
  (ho : ∀ R : LineCocycle E X X, (canonicalLine E X).intersectionNumber d R = 0 →
    L.intersectionNumber d R = 0) (ht : t ≠ 0)
  (hll : L.intersectionNumber d L = 0)

example {k n : ℕ} (hn : 0 < n)
    {v : ((L.tensor ((canonicalLine E X).power k)).power n).sections} (hv : v ≠ 0) :
    (∃ j : ℕ, k < j ∧ (j : ℤ) ≤ ((line (point b)).pullback hp).intersectionNumber d L ∧
      ∃ (S : Set X) (D : IsAnalyticHypersurface E S) (Y : CompactNormalization E S),
      (canonicalLine E X).intersectionNumber d D.reducedLine = 0 ∧
      D.reducedLine.intersectionNumber d D.reducedLine = 0 ∧ curveGenus Y.Source = 1 ∧
      IsSmoothHypersurface ℂ E S ∧
      (L.pullback Y.holomorphic).picardClass = (D.reducedLine.pullback Y.holomorphic).picardClass ^ j) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  larger_exponent_of_shift_or_excess ha h hk hp hs b hz hq hg hf hfl hkl ho ht hn hv

example :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_excess_of_effective_shift ha h hk hp hs b hz hq hg hf hfl hkl ho ht hll

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {d : finrank ℂ E = 2}
  (ha : algebraicDimension E X = 2)
  (h : (canonicalLine E X).IsNefOnCurves d)
  (hk : kodairaDimension E X = ⊥)
variable {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C] {p : X → C}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hz : canonicalSquare X d = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)

example (hg : curveGenus C = 1) :
    ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  second_excess_of_genus_one_base ha h hk hp hs hz hq hg

example :
    kodairaDimension E X ≠ ⊥ ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  kodairaDimension_ne_bot_of_nef_or_obstruction ha h

example (d : finrank ℂ E = 2) :
    ((canonicalLine E X).IsNefOnCurves d ↔
      IsMinimalSurface E X ∧ (algebraicDimension E X ≤ 1 ∨ kodairaDimension E X ≠ ⊥)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  canonical_curve_test_or_obstruction d

end

section
open Function Module LineCocycle holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)

example {C : Type} [TopologicalSpace C] [ChartedSpace ℂ C]
    [IsManifold 𝓘(ℂ) ∞ C] [CompactSpace C] [ConnectedSpace C] [T2Space C] [Nontrivial C]
    {p : X → C} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) : curveGenus C ≤ 1 :=
  hm.curveGenus_le_one_of_kodairaDimension_zero hk hp hc

example (e : Basis (Fin 2) ℂ E) {α β : holomorphicOneForms E X} (h : wedge e α β ≠ 0) :
    Injective ((wedge e α).prod (wedge e β)) :=
  injective_wedge_pair e h

example (hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1))
    (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 :=
  hm.irregularity_of_full_periods_of_kodairaDimension_zero hk rfl hb hq

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 2) (hb : 4 ≤ firstBettiNumber X) :
    IsComplexTorus E X :=
  hm.torus_of_full_periods_of_kodairaDimension_zero hk ht hq hb

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 1) (hb : firstBettiNumber X = 2) :
    IsBiellipticSurface E X :=
  hm.bielliptic_of_full_periods_of_kodairaDimension_zero hk ht hq hb

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) :
    firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ∨
    ∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_eq_twice_irregularity_or_obstruction d ha

end

section
open Function Module LineCocycle Matrix

example {I : Type} [Fintype I] {Q : Matrix I I ℤ}
    (hs : Q.IsSymm) (hn : ∀ x, x ⬝ᵥ Q *ᵥ x ≤ 0)
    {x : I → ℤ} (hx : x ⬝ᵥ Q *ᵥ x = 0) (y : I → ℤ) : y ⬝ᵥ Q *ᵥ x = 0 :=
  IntersectionMatrix.dotProduct_eq_zero_of_nonpos hs hn hx y

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι μ ν : Type} {L : LineCocycle E X ι} {s : L.sections}
  {J : LineCocycle E X μ} {t : J.sections} {R : LineCocycle E X ν} {a : R.sections}
  (D : IsCompactDivisor s) (d : finrank ℂ E = 2)
  (hJ : {x | t.val x = 0} ⊆ {x | s.val x = 0})
  (hR : {x | a.val x = 0} ⊆ {x | s.val x = 0})
  (h₀ : ∀ i, (D.componentDivisor i).degree d L = 0)

example : J.intersectionNumber d J ≤ 0 :=
  D.square_nonpos_of_supported d hJ h₀

example (hj : J.intersectionNumber d J = 0) : J.intersectionNumber d R = 0 :=
  D.orthogonal_of_supported_of_square_zero d hJ hR h₀ hj

example (hz : ∃ x, s.val x = 0) :
    ∃ (μ : Type) (F : LineCocycle E X μ) (u : F.sections) (B : IsCompactDivisor u),
      DividesSection u s ∧ B.IsNumericallyConnected d ∧ F.intersectionNumber d F = 0 :=
  D.exists_numericallyConnected_isotropic_part d h₀ hz

example (h : J.IsNefOnCurves d) (ho : J.intersectionNumber d L = 0) :
    J.intersectionNumber d R = 0 :=
  D.orthogonal_of_supported_of_nef h ho hR

example [ConnectedSpace X] (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
    {m : ℕ} {u : ((canonicalLine E X).power m).sections} (hu : u ≠ 0)
    (hz : ∃ x, u.val x = 0) :
    ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections) (D : IsCompactDivisor s),
      DividesSection s u ∧ D.IsNumericallyConnected hm.dimension ∧
      F.intersectionNumber hm.dimension F = 0 ∧
      (canonicalLine E X).intersectionNumber hm.dimension F = 0 ∧
      arithmeticGenus s = 1 ∧
      (∀ i, (D.componentDivisor i).degree hm.dimension ((canonicalLine E X).tensor F) = 0) ∧
      finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1 :=
  hm.exists_genus_one_part_of_kodairaDimension_zero hk hu hz

end

section
open Function Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)
  (hb : ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X)
  (hg : finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1)
  (hf : F.intersectionNumber hm.dimension F = 0)
  (ho : (canonicalLine E X).intersectionNumber hm.dimension F = 0)

example (n : ℕ) : finrank ℂ (((canonicalLine E X).tensor F).power n).sections ≤
    plurigenus E X ((m + 1) * n) :=
  hd.finrank_adjoint_power_le hs hu n

example (ht : 0 < finrank ℂ (((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))).sections) :
    0 < plurigenus E X 1 :=
  hd.plurigenus_one_pos_of_successor hs hu hk.le ht

example (ht : let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
              0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2)) :
    finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 :=
  hm.irregularity_of_successor_adjoint hs hu hd hk ha hb hg hf ho ht

example : ((¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) ∧
      finrank ℂ (holomorphicCohomology E X 2) = plurigenus E X 1 ∧
      finrank ℂ ((canonicalLine E X).cohomology 2) = 1) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  top_comparisons_or_line_discrepancy

example (d : finrank ℂ E = 2) (D : IsCompactDivisor s)
    (hc : D.IsNumericallyConnected d) (hgen : arithmeticGenus s = 1)
    (hdeg : ∀ i, (D.componentDivisor i).degree d ((canonicalLine E X).tensor F) = 0)
    (ht : 0 < finrank ℂ ((canonicalLine E X).cohomology 2))
    (hp : 0 < m) (hno : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    let T := ((canonicalLine E X).tensor F).power (↑(m + 1 : ℕ))
    0 < finrank ℂ (T.cohomology 1) ∧ Subsingleton (T.cohomology 2) :=
  D.successor_cohomology_of_component_degrees d hc hgen hdeg ht hp hu hs hno

example (hp : 0 < m) (hz : ∃ x, u.val x = 0) :
    (finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1 ∧
      4 ≤ firstBettiNumber X ∧
      ∃ (ι : Type) (F : LineCocycle E X ι) (s : F.sections),
        s ≠ 0 ∧ DividesSection s u ∧ IsConnected {x | s.val x = 0} ∧
        finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.irregularity_of_pluricanonical_divisor_or_obstruction hk hu ha hp hz

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι κ ν : Type*} {L : LineCocycle E X ι} {A : LineCocycle E X κ}
  {B : LineCocycle E X ν} {s : A.sections} {t : B.sections}

example (hs : s ≠ 0) (hb : finrank ℂ B.sections ≤ 1)
    (he : A.picardClass = B.picardClass) : DividesSection s t :=
  dividesSection_of_finrank_le_one_of_picardClass_eq hs t hb he

example (hl : (L.power (↑(2 : ℕ))).IsTrivial) (h : ¬ L.IsTrivial)
    (ht : t ≠ 0) (hb : finrank ℂ (B.power (↑(2 : ℕ))).sections ≤ 1)
    (he : A.picardClass * L.picardClass = B.picardClass) : Subsingleton A.sections :=
  subsingleton_of_torsion_difference_of_power_bound (n := 2) (by decide) hl h ht hb he

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {ι : Type} {F : LineCocycle E X ι} {s : F.sections}
  {m : ℕ} {u : ((canonicalLine E X).power m).sections}
  (hs : s ≠ 0) (hu : u ≠ 0) (hd : DividesSection s u)
  (hk : kodairaDimension E X ≤ 0)
  {v : (canonicalLine E X).sections} (hv : v ≠ 0)
  (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
  (hb : 3 ≤ firstBettiNumber X)
  (hc : IsPreconnected {x | s.val x = 0})
  (hg : finrank ℂ (moduleCohomology (divisorStructureModule s) 1) = 1)
  (hχ : finrank ℂ (holomorphicCohomology E X 1) ≤
    1 + finrank ℂ (holomorphicCohomology E X 2))

example {κ : Type*} {A : LineCocycle E X κ} (ht : A.IsTorsion) (hn : ¬ A.IsTrivial) :
    Subsingleton (A.Hom (canonicalLine E X)) ∧
      Subsingleton ((F.homLine A).Hom (canonicalLine E X)) :=
  hd.subsingleton_torsion_maps hs hu hk hv ht hn

example : ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  hd.second_excess_of_torsion_restriction hs hu hk hv d ha hb hc hg hχ

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

example {m : ℕ} (hp : 0 < m) {u : ((canonicalLine E X).power m).sections}
    (hu : u ≠ 0) (hz : ∃ x, u.val x = 0) :
    (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.obstruction_of_pluricanonical_zero hk ha hp hu hz

example : 0 < canonicalOrder E X ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.canonicalOrder_pos_of_kodairaDimension_zero_or_obstruction hk ha

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (hk : kodairaDimension E X = 0)
  (ha : algebraicDimension E X = 2)

example (ht : 0 < canonicalOrder E X)
    (hq : finrank ℂ (holomorphicCohomology E X 1) = 0) :
    IsK3Surface E X ∨ IsEnriquesSurface E X ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) :=
  k3_or_enriques_of_irregularity_zero_or_excess hm.dimension ha ht hq

example : (IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.kodaira_zero_classes_or_obstruction hk ha

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) :
    (IsK3Surface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 1) ∧
      (IsEnriquesSurface E X ↔ firstBettiNumber X = 0 ∧ canonicalOrder E X = 2) ∧
      (IsBiellipticSurface E X ↔ firstBettiNumber X = 2) ∧
      (IsComplexTorus E X ↔ firstBettiNumber X = 4) :=
  recognition_of_k3_enriques_bielliptic_or_torus d h

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) :
    IsMinimalSurface E X ∧ kodairaDimension E X = 0 :=
  minimal_kodaira_zero_of_k3_enriques_bielliptic_or_torus d h

example (d : finrank ℂ E = 2) :
    (IsMinimalSurface E X ∧ kodairaDimension E X = 0 ↔
      IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber d A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  minimal_kodaira_zero_iff_or_obstruction d ha

example (d : finrank ℂ E = 2) (h : IsK3Surface E X ∨ IsEnriquesSurface E X ∨ IsBiellipticSurface E X ∨ IsComplexTorus E X)
    (hb : firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) :
    ((IsK3Surface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∨
      (IsEnriquesSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∨
      (IsBiellipticSurface E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∨
      (IsComplexTorus E X ∧ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) :=
  hodge_cases_of_k3_enriques_bielliptic_or_torus d h hb

example :
    ((IsK3Surface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E X ↔ finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  hm.kodaira_zero_hodge_recognition_or_obstruction hk ha

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (ha : algebraicDimension E X = 2) (hk : kodairaDimension E X = 0)

example : firstPluricanonicalDegree E X = firstPluricanonicalDegree E M.Space :=
  M.firstPluricanonicalDegree_eq

example : canonicalOrder E X = if M.steps = 0 then canonicalOrder E M.Space else 0 :=
  M.canonicalOrder_eq_ite_steps

example (N : MinimalModel E X) : canonicalOrder E M.Space = canonicalOrder E N.Space :=
  M.canonicalOrder_eq_canonicalOrder N

example : IsMinimalSurface E X ↔ canonicalSquare X M.finrank = 0 :=
  M.minimal_iff_square_zero_of_kodairaDimension_zero hk

example : (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨ IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_classes_or_obstruction ha hk

example :
    (firstPluricanonicalDegree E X = canonicalOrder E M.Space ∧
      0 < canonicalOrder E M.Space ∧
      (∀ n : ℕ, plurigenus E X n = if canonicalOrder E M.Space ∣ n then 1 else 0)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_period_or_obstruction ha hk

example : ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
        firstPluricanonicalDegree E X = 2) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.betti_recognition_of_algebraicDimension_two_or_obstruction ha

example : ((IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 1) ∧
      (IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 0 ∧ plurigenus E X 1 = 0) ∧
      (IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ plurigenus E X 1 = 0) ∧
      (IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧
        Module.finrank ℂ (holomorphicCohomology E X 1) = 2 ∧ plurigenus E X 1 = 1)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.hodge_recognition_of_algebraicDimension_two_or_obstruction ha

example : ((firstPluricanonicalDegree E X = 1 ∨ firstPluricanonicalDegree E X = 2 ∨
      firstPluricanonicalDegree E X = 3 ∨ firstPluricanonicalDegree E X = 4 ∨
      firstPluricanonicalDegree E X = 6) ∧ plurigenus E X 12 = 1 ∧
      (∀ n : ℕ, plurigenus E X (n + 12) = plurigenus E X n)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      ∃ J : LineCocycle E M.Space M.Space, finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
      finrank ℂ (J.cohomology 2) :=
  M.kodaira_zero_plurigenera_or_obstruction ha hk

end

section
open Module LineCocycle
open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)

example (hk : kodairaDimension E X = ⊥) :
    ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.ruled_or_plane_of_algebraicDimension_two_or_obstruction ha hk

example :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E X ∨ IsEnriquesSurface E X ∨
          IsBiellipticSurface E X ∨ IsComplexTorus E X)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E X) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E X)) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.classification_of_algebraicDimension_two_or_obstruction ha

example (M : MinimalModel E X) :
    ((kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space)) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) :=
  M.classification_of_algebraicDimension_two_or_obstruction ha

end

section
open Module LineCocycle
open scoped Topology ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (b : ℂ) : Filter.Tendsto (fun z : ℂ ↦ jacobian ProjectivePlane.pivotChange (z,b))
    (Bornology.cobounded ℂ) (𝓝 0) :=
  ProjectivePlane.tendsto_jacobian_pivotChange b

example (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) (d : finrank ℂ E = 2)
    {m : ℕ} (hm : 0 < m) : canonicalPower E X (m : ℤ) = ⊥ :=
  ProjectivePlane.canonicalPower_eq_bot_of_plane e d hm

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [Nontrivial B] {p : X → B} (d : finrank ℂ E = 2)
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    kodairaDimension E X = ⊥ :=
  h.kodairaDimension_eq_bot_of_sphere d

example (d : finrank ℂ E = 2) (h : (∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) :
    kodairaDimension E X = ⊥ :=
  kodairaDimension_eq_bot_of_ruled_or_plane d h

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : X → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E X (Fin 2 → X), 0 < A.intersectionNumber hm.dimension A ∧
        firstBettiNumber X < ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections ≠
        finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E X X) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          finrank ℂ (J.cohomology 2) :=
  hm.negative_recognition_of_algebraicDimension_two_or_obstruction ha

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2) :
    (((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
      (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
      (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)) ↔
      kodairaDimension E X = ⊥) ∨
      (∃ A : LineCocycle E M.Space (Fin 2 → M.Space), 0 < A.intersectionNumber M.finrank A ∧
        firstBettiNumber M.Space < ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) ∨
      (∃ J : LineCocycle E M.Space M.Space, Module.finrank ℂ (J.homLine (canonicalLine E M.Space)).sections ≠
        Module.finrank ℂ (J.cohomology 2)) ∨
      ∃ (L : LineCocycle E M.Space M.Space) (s : (L.power (2 : ℕ)).sections)
        (hs : ∀ x, s.val x ≠ 0) (_ : ConnectedSpace (L.Root s (by decide) hs))
        (m : MinimalModel E (L.Root s (by decide) hs)),
        ∃ J : LineCocycle E m.Space m.Space, Module.finrank ℂ (J.homLine (canonicalLine E m.Space)).sections <
          Module.finrank ℂ (J.cohomology 2) :=
  M.negative_recognition_of_algebraicDimension_two_or_obstruction ha

end

section

-- Dolbeault and harmonic classes of a locally framed module, in arbitrary rank.
open CategoryTheory ANNS.ChapterIII.ComplexGeometry
open HolBundle.Presentation ANNSComparison
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {n r : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
  (hf : HolomorphicModule.HasLocalFrames N r)
  (g : Fundamental.Metric (pure E X e)) (h : (framedBundle E X e N hf).data.Metric)

example (q : ℕ) (u : moduleCohomology N q) :
    ∃! v, harmonicEquiv E X e N hf g h q v = u :=
  existsUnique_harmonic E X e N hf g h q u

example {q : ℕ} (hq : n < q) : Subsingleton (moduleCohomology N q) :=
  subsingleton_cohomology E X N hf (by
    have hd := e.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)
    omega)

example (e0 : E ≃L[ℂ] (Fin 0 → ℂ)) (h0 : HolomorphicModule.HasLocalFrames N 0) :
    Subsingleton (moduleCohomology N 1) :=
  subsingleton_cohomology E X N h0 (by
    have hd := e0.toLinearEquiv.finrank_eq.trans (Module.finrank_fin_fun ℂ)
    omega)

example : (FrechetOperator.operator (DolIndex.complex g h 0)).index = moduleEulerChar N :=
  (dolbeaultOperatorIndex_eq_operator E X N hf e g h).symm.trans
    (dolbeaultOperatorIndex_eq_eulerChar E X N hf)

example : (DolFinite.finiteFormOperator g h 0).index = moduleEulerChar N := by
  rw [DolFinite.finiteFormOperator_index, ← dolbeaultOperatorIndex_eq_operator E X N hf e g h,
    dolbeaultOperatorIndex_eq_eulerChar]

example (hn : n = 0) : DolFinite.finiteOperator g h 0 = 0 :=
  DolFinite.finiteOperator_dim_zero g h 0 hn

example (e0 : E ≃L[ℂ] (Fin 0 → ℂ)) (h0 : HolomorphicModule.HasLocalFrames N 0)
    (g0 : Fundamental.Metric (pure E X e0)) (k0 : (framedBundle E X e0 N h0).data.Metric) :
    (FrechetOperator.operator (DolIndex.complex g0 k0 0)).index = moduleEulerChar N :=
  (dolbeaultOperatorIndex_eq_operator E X N h0 e0 g0 k0).symm.trans
    (dolbeaultOperatorIndex_eq_eulerChar E X N h0)

end

section

-- The abstract comparisons apply to arbitrary bundle rank.
open CategoryTheory ANNS.ChapterIII.ComplexGeometry
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  {A : Atlas Y} {F : Serre.Coefficients A} {r n q l : ℕ}
  {B : HolBundle.Object A r} (b : A.Pure n) (u : F ≅ B.sheaf)

example (h : q + l = n) :
    Serre.Group A F q ≃ₗ[ℂ] Module.Dual ℂ (Serre.Group A (Serre.twist b F) l) :=
  SerreDuality.groupEquiv b u h

example (h : n < q) : Subsingleton (Serre.Group A F q) :=
  SerreDuality.exceeds_abstract b u h

end

section

-- Serre duality for line bundles and vanishing above the dimension.
open IsManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X]
variable {ι : Type*} (L : LineCocycle E X ι)

example {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (h : q + l = n) :
    L.cohomology q ≃ₗ[ℂ] Module.Dual ℂ ((L.homLine (canonicalLine E X)).cohomology l) :=
  L.serreCohomologyEquiv e h

example {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (y : (L.homLine (canonicalLine E X)).sections)
    (f : Module.Dual ℂ (L.homLine (canonicalLine E X)).sections) :
    ∃ ξ : L.cohomology n, L.topCohomologyEquiv e ξ y = f y := by
  obtain ⟨x, rfl⟩ := (L.topCohomologyEquiv e).surjective f
  exact ⟨x, rfl⟩

example (hd : finrank ℂ E = 2) :
    finrank ℂ (L.cohomology 2) = finrank ℂ (L.homLine (canonicalLine E X)).sections := by
  exact (congrArg (fun j : ℕ => finrank ℂ (L.cohomology j)) hd.symm).trans
    L.finrank_top_cohomology

example (hd : finrank ℂ E = 2) :
    finrank ℂ (L.cohomology 1) = finrank ℂ ((L.homLine (canonicalLine E X)).cohomology 1) :=
  L.finrank_serre hd.symm

example (hd : finrank ℂ E = 2) (x y : L.cohomology 3) : x = y :=
  (L.subsingleton_cohomology_of_finrank_lt (q := 3) (by omega)).elim x y

example (hd : finrank ℂ E = 2) :
    finrank ℂ ((canonicalLine E X).cohomology 1) = finrank ℂ (holomorphicCohomology E X 1) :=
  SerreDuality.dual_canonical E X (ANNSComparison.model E hd) (by decide)

example (hd : finrank ℂ E = 2) :
    finrank ℂ (holomorphicCohomology E X 2) = finrank ℂ (canonicalLine E X).sections :=
  SerreDuality.dual_structure E X (ANNSComparison.model E hd)

example (hd : finrank ℂ E = 2) :
    Subsingleton (holomorphicCohomology E X 3) :=
  SerreDuality.vanishes_structure E X (ANNSComparison.model E hd) (by decide)
end

section
open Module
open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (f : X → X) (h : IsModificationOffFinite E f) (d : finrank ℂ E = 2) :
    Function.Bijective (FirstHomology.map (⟨f,h.holomorphic.continuous⟩ : C(X,X))) :=
  h.bijective_firstHomology_map d.ge

example : firstBettiNumber ProjectivePlane = 0 := ProjectivePlane.firstBettiNumber_eq_zero

example (h : IsRationalSurface E X) : Subsingleton (FirstHomology X) :=
  h.subsingleton_firstHomology

example {g : ℕ} (h : IsRuledSurface E X g) (hg : 0 < g) :
    1 < firstBettiNumber X := h.one_lt_firstBettiNumber hg

example (M N : MinimalModel E X) {c c' : SurfaceClass}
    (h : M.HasClass c) (h' : N.HasClass c') : c = c' := M.class_unique N h h'

example (M : MinimalModel E X) (h : M.HasClass .enriques) :
    firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 2 :=
  (show kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧ firstPluricanonicalDegree E X = 2
    from M.matches_of_hasClass h).2

example (M : MinimalModel E X) :
    IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1 :=
  M.isSecondaryKodairaSurface_iff

example (M : MinimalModel E X) (he : ∃ c, M.HasClass c) :
    M.HasClass .properlyElliptic ↔ kodairaDimension E X = 1 :=
  M.hasClass_iff_matches_of_exists he .properlyElliptic

end

section
open Module LineCocycle CurveDivisor
open scoped RiemannSphere

example {G : Type*} [AddCommGroup G] [Module ℤ G] {B : LinearMap.BilinForm ℤ G}
    (hs : B.IsSymm) (hu : Function.Surjective B) (k f : G)
    (hc : ∀ x, 2 ∣ B x x - B k x) (h₀ : B f f = 0) (hk : B k f = -2) :
    ∃ x, B f x = 1 := exists_pairing_one_of_isotropic hs hu k f hc h₀ hk

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type} {F : LineCocycle E X ι}
variable {u : F.sections} {S : Set X}

example (ha : algebraicDimension E X = 2)
    (h₂ : Subsingleton (holomorphicCohomology E X 2)) (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2) :
    ∃ A : LineCocycle E X X, F.intersectionNumber d A = 1 :=
  exists_intersection_one_of_isotropic ha h₂ hf hk

example (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (κ : Type) (A : LineCocycle E X κ), F.intersectionNumber d A = 1 ∧
      finrank ℂ A.sections + 1 < finrank ℂ (F.tensor A).sections :=
  h.exists_jump_of_isotropic ha hf hk hne

example (hr : F.IsReducedSection u S) (hi : IsIrreducibleAnalyticSubset E S)
    (h : F.IsNefOnCurves d) (ha : algebraicDimension E X = 2)
    (hf : F.intersectionNumber d F = 0)
    (hk : (canonicalLine E X).intersectionNumber d F = -2)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
      F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
      Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite :=
  hr.exists_twisted_pair_of_isotropic hi h ha hf hk hne

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) (b : B) :
    (canonicalLine E X).intersectionNumber d ((line (point b)).pullback h.1) = -2 :=
  (h.sphere_fiber_numbers d b).2.2.2

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (F : LineCocycle E X B) (v w : F.sections),
      (∀ x, v.val x ≠ 0 ∨ w.val x ≠ 0) ∧ F.intersectionNumber d F = 0 ∧
      ∃ (A : LineCocycle E X X) (s : A.sections) (t : (F.tensor A).sections),
        F.intersectionNumber d A = 1 ∧ Dense {x | s.val x ≠ 0} ∧
        Dense {x | t.val x ≠ 0} ∧ (commonZeros s t).Finite :=
  h.exists_twisted_pair_of_genus_zero d ha hg hne

end

section
open Module LineCocycle PointBlowup
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {ι κ : Type} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite) (ha : a ∈ commonZeros s t) :
    ∃ m : ℕ, 0 < m ∧ ∃ u : (transformLine e a L m).sections, ∃ v : (transformLine e a K m).sections,
      Dense {x | u.val x ≠ 0} ∧ Dense {x | v.val x ≠ 0} ∧ (commonZeros u v).Finite :=
  exists_paired_transform e a hs ht hf ha

example (e : E ≃L[ℂ] ℂ × ℂ) (a : X) (n : ℕ) (u : L.Hom K) (x : PointBlowup e a) :
    (transformHom e a n u).val x = u.val (blowdown e a x) :=
  transformHom_apply e a n u x

example (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : commonZeros s t = ∅) :
    ∃ b : Fin 3 → K.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  exists_generating_triple u v huv he

example (d : finrank ℂ E = 2)
    (hs : Dense {x | s.val x ≠ 0}) (ht : Dense {x | t.val x ≠ 0})
    (hf : (commonZeros s t).Finite)
    (u v : L.Hom K) (huv : ∀ x, u.val x ≠ 0 ∨ v.val x ≠ 0)
    (he : K.intersectionNumber d K = L.intersectionNumber d K + 1) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  exists_triple_on_modification d hs ht hf u v huv he

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) (hg : curveGenus B = 0)
    (hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2)) :
    ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : ChartedSpace E Z)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Z) (_ : CompactSpace Z) (_ : T2Space Z)
      (_ : ConnectedSpace Z) (π : Z → X), IsModificationOffFinite E π ∧
      ∃ (μ : Type) (H : LineCocycle E Z μ), H.intersectionNumber d H = 1 ∧
        ∃ b : Fin 3 → H.sections, ∀ x, (fun j ↦ (b j).val x) ≠ 0 :=
  h.exists_triple_of_genus_zero d ha hg hne

end

section
open Module LineCocycle ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)

example {κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
    {s : L.sections} {t : K.sections}
    (hu : L.intersectionNumber d K = 1) (hs : Dense {x | s.val x ≠ 0})
    (hf : (commonZeros s t).Finite) :
    ∃ x, commonZeros s t = {x} ∧
      Function.Injective ((sectionDifferential s x).prod (sectionDifferential t x)) :=
  exists_unique_transverse_of_finite hu hs hf

example {i : Fin 3} {p : ProjectivePlane}
    (hp : p ∈ (affine i).source) :
    threeSectionMap b h ⁻¹' {p} =
      commonZeros (b (i.succAbove 0) - (affine i p).1 • b i)
        (b (i.succAbove 1) - (affine i p).2 • b i) :=
  threeSectionMap_fiber b h hp

example (hu : H.intersectionNumber d H ≠ 0) :
    Function.Surjective (threeSectionMap b h) :=
  surjective_threeSectionMap_of_ne_zero b h hu

example (hu : H.intersectionNumber d H = 1) (p : ProjectivePlane)
    (hf : (threeSectionMap b h ⁻¹' {p}).Finite) :
    ∃ x, threeSectionMap b h ⁻¹' {p} = {x} ∧
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (threeSectionMap b h) x :=
  regular_singleton_of_finite_threeSectionMap_fiber b h hu p hf

end

section
open Module LineCocycle

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  {f : X → Y} (hf : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f)
  [CompactSpace X] [ConnectedSpace X] [T2Space X] [T2Space Y] [Infinite Y]
  {ι : Type*} {H : LineCocycle E X ι}

example (x : X) : (jacobianHom hf).val x = (modelDifferential E E f x).det :=
  jacobianHom_eq_det hf x

example (hp : IsProperMap f) (hs : Function.Surjective f) {S : Set Y} (hS : S.Finite)
    (hr : ∀ y ∉ S, ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f :=
  isModificationOffFinite_of_regular_singletons hf hp hs hS hr

example (d : finrank ℂ E = 2) (hs : Function.Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t) :
    {y | (f ⁻¹' {y}).Infinite}.Finite :=
  finite_infinite_fibers_of_surjective hf d hs heq

example (d : finrank ℂ E = 2) (hs : Function.Surjective f)
    (heq : ∀ y : Y, ∃ s t : H.sections, s ≠ 0 ∧ f ⁻¹' {y} = commonZeros s t)
    (hr : ∀ y : Y, (f ⁻¹' {y}).Finite →
      ∃ x, f ⁻¹' {y} = {x} ∧ IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ f x) :
    IsModificationOffFinite E f :=
  isModificationOffFinite_of_fiber_equations hf d hs heq hr

end

section
open Module LineCocycle
open scoped ENat ProjectivePlane RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {d : finrank ℂ E = 2} {ι : Type*} {H : LineCocycle E X ι}
  (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0)
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] (e : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)

example (hu : H.intersectionNumber d H = 1) :
    IsModificationOffFinite E (e.symm ∘ threeSectionMap b h) :=
  isModificationOffFinite_threeSectionMap b h e hu

end

section
open Module LineCocycle
open scoped ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Z : Type} [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z]
  [CompactSpace Z] [T2Space Z] [ConnectedSpace Z] {π : Z → X}
  {ι : Type*} {H : LineCocycle E Z ι}

example (d : finrank ℂ E = 2)
    (hπ : IsModificationOffFinite E π) (hu : H.intersectionNumber d H = 1)
    (b : Fin 3 → H.sections) (h : ∀ x, (fun j ↦ (b j).val x) ≠ 0) :
    IsRationalSurface E X :=
  isRationalSurface_of_triple_on_modification d hπ hu b h

example {g : ℕ} (h : IsRuledSurface E X g) : IsRationalSurface E X ↔ g = 0 :=
  h.isRationalSurface_iff_genus_zero

end

section
open Module LineCocycle

open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (ha : algebraicDimension E X = 1) :
    ∃! c, M.HasClass c :=
  M.existsUnique_hasClass_of_exists (M.exists_hasClass_of_algebraicDimension_one ha)

example (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    : ∃ c, M.HasClass c :=
  M.exists_hasClass_of_cases h₀ h₂

example (N : MinimalModel E X) (hM : ∃ c, M.HasClass c) (hN : ∃ c, N.HasClass c) :
    M.HasClass .rational ↔ N.HasClass .rational :=
  M.hasClass_iff_of_exists N hM hN .rational

example (d : finrank ℂ E = 2)
    (he : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) :=
  ten_classes_of_membership d he

end

section
open Module LineCocycle
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p)

example : ∃ A : LineCocycle ℂ B B, ∃ v : (A.pullback f.holomorphic).Hom (canonicalLine E X), v ≠ 0 :=
  f.exists_hom_canonical_from_base

example (ha : algebraicDimension E X ≤ 1) {i : RiemannSphere → X}
    (C : IsExceptionalCurveOfFirstKind E i)
    {ι : Type*} (A : LineCocycle ℂ B ι) :
    (A.pullback f.holomorphic).degreeOnCurve C.holomorphic = 0 :=
  f.degreeOnExceptional_pullback_eq_zero ha C A

example {i j : RiemannSphere → X} (C : IsExceptionalCurveOfFirstKind E i)
    (D : IsExceptionalCurveOfFirstKind E j) (d : finrank ℂ E = 2)
    (ha : algebraicDimension E X ≤ 1) (hne : Set.range i ≠ Set.range j) :
    Disjoint (Set.range i) (Set.range j) :=
  C.disjoint_of_algebraicDimension_le_one D d ha hne

end

section
open Module
open scoped RiemannSphere

variable {E X Y Z : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace E Z] [IsManifold 𝓘(ℂ,E) ∞ Z] [T2Space Z]
  [FiniteDimensional ℂ E] [hK : CompactSpace X] [hX : ConnectedSpace X]
  {p : X → Y} {q : X → Z}

example {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) :
    d ≤ n ∧ ∃! r : Z → Y, IsBlowdownSequence E (n - d) r ∧ r ∘ q = p :=
  hp.existsUnique_factor_of_algebraicDimension_le_one hy ha hq

example {n d : ℕ} (hp : IsBlowdownSequence E n p) (hy : IsMinimalSurface E Y)
    (ha : algebraicDimension E X ≤ 1) (hq : IsBlowdownSequence E d q) (hz : IsMinimalSurface E Z) :
    n = d ∧ ∃! φ : Y ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ Z, ∀ x, φ (p x) = q x :=
  hp.comparison_of_algebraicDimension_le_one hy ha hq hz

end

section
open Module LineCocycle
open scoped ENat RiemannSphere ProjectivePlane

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) (N : MinimalModel E X)

example (ha : algebraicDimension E X ≤ 1) (x y : X) :
    M.projection x = M.projection y ↔ N.projection x = N.projection y :=
  M.projection_eq_iff_of_algebraicDimension_le_one N ha x y

example (h₂ : algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    {c : SurfaceClass} (hc : M.HasClass c) (hr : c ≠ .rational) (hu : c ≠ .ruled) :
    M.steps = N.steps ∧
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
      ∀ x, φ (M.projection x) = N.projection x :=
  M.comparison_of_hasClass_of_cases N h₂ hc hr hu

example (d : finrank ℂ E = 2)
    (h₀ : ∀ M : MinimalModel E X, algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (h₂ : ∀ M : MinimalModel E X, algebraicDimension E X = 2 →
      (kodairaDimension E X = ⊥ ∧
        ((∃ (B : Type) (_ : TopologicalSpace B) (_ : ChartedSpace ℂ B) (_ : IsManifold 𝓘(ℂ) ∞ B)
            (_ : T2Space B) (_ : CompactSpace B) (_ : ConnectedSpace B) (_ : Nontrivial B)
            (p : M.Space → B), IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) ∨
          Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane))) ∨
      (kodairaDimension E X = 0 ∧
        (IsK3Surface E M.Space ∨ IsEnriquesSurface E M.Space ∨
          IsBiellipticSurface E M.Space ∨ IsComplexTorus E M.Space)) ∨
      (kodairaDimension E X = 1 ∧ IsProperlyEllipticSurface E M.Space) ∨
      (kodairaDimension E X = 2 ∧ IsSurfaceOfGeneralType E M.Space))
    :
    (∃ M : MinimalModel E X, ∃ c, M.HasClass c) ∧
      (∃! c : SurfaceClass, ∀ M : MinimalModel E X, M.HasClass c) ∧
      (∀ M : MinimalModel E X, ∀ c : SurfaceClass,
        M.HasClass c ↔ c.Matches (kodairaDimension E X) (firstBettiNumber X)
          (firstPluricanonicalDegree E X)) ∧
      (∀ (M N : MinimalModel E X) (c : SurfaceClass), M.HasClass c →
        c ≠ .rational → c ≠ .ruled →
        M.steps = N.steps ∧ ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space,
          ∀ x, φ (M.projection x) = N.projection x) :=
  ten_classes_and_comparison_of_cases d h₀ h₂

end

section SurfaceClassification

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (d : finrank ℂ E = 2) :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X + 1 :=
  SurfaceAnalysis.Potentials.twice_irregularity_le d

example {d : finrank ℂ E = 2} {ι : Type} (L : LineCocycle E X ι)
    (h : 0 < L.intersectionNumber d L) :
    ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X :=
  SurfaceAnalysis.Curvature.full_periods_of_positive_square L h

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2) :
    firstBettiNumber X = ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) :=
  firstBetti_eq_twice_irregularity_of_algebraicDimension_two d ha

example {d : finrank ℂ E = 2} {ι κ : Type*} (A : LineCocycle E X ι)
    (ha : algebraicDimension E X = 2) (hA : 0 < A.intersectionNumber d A)
    (L : LineCocycle E X κ) (ho : A.intersectionNumber d L = 0) :
    L.intersectionNumber d L ≤ 0 := by
  have h := LineCocycle.intersection_index_inequality ha hA L
  rw [ho, zero_pow (by decide : 2 ≠ 0)] at h
  exact nonpos_of_mul_nonpos_right h hA

example (d : finrank ℂ E = 2) (hm : IsMinimalSurface E X) (ha : algebraicDimension E X ≤ 1) :
    (canonicalLine E X).IsNefOnCurves d :=
  (canonical_curve_test d).mpr ⟨hm, .inl ha⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 4) :
    ∃ M : MinimalModel E X, IsComplexTorus E M.Space := by
  obtain ⟨⟨M⟩, h⟩ := recognition_of_algebraicDimension_zero d ha
  exact ⟨M, (h M).2.2.mpr hb⟩

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 0) : IsK3Surface E M.Space :=
  ((recognition_of_algebraicDimension_zero M.finrank ha).2 M).2.1.mpr hb

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hb : firstBettiNumber X = 1) : IsClassVII E M.Space :=
  ((recognition_of_algebraicDimension_zero M.finrank ha).2 M).1.mpr hb

example (M : MinimalModel E X) (ha : algebraicDimension E X = 0)
    (hk : kodairaDimension E X ≠ ⊥) : canonicalOrder E M.Space = 1 := by
  rcases M.classification_of_algebraicDimension_zero ha with h | h
  · exact (hk h.2.1).elim
  · exact h.2.1

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 0)
    (hv : ¬ IsClassVII E X) (ht : ¬ IsComplexTorus E X) : IsK3Surface E X :=
  ((hm.classification_of_algebraicDimension_zero ha).resolve_left hv).resolve_right ht

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) {m : ℕ} (hp : 0 < m)
    (s : ((canonicalLine E X).power m).sections) (hs : s ≠ 0) :
    ∀ x, s.val x ≠ 0 :=
  hm.pluricanonical_ne_zero_of_kodaira_zero hk ha hp hs

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (h : firstBettiNumber X = 2) :
    IsBiellipticSurface E M.Space :=
  (M.betti_recognition_of_algebraicDimension_two ha).2.2.1.mpr ⟨hk, h⟩

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (hq : finrank ℂ (holomorphicCohomology E X 1) = 0)
    (hp : plurigenus E X 1 = 0) : IsEnriquesSurface E M.Space :=
  (M.hodge_recognition_of_algebraicDimension_two ha).2.1.mpr ⟨hk, hq, hp⟩

example (d : finrank ℂ E = 2) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 0) (n : ℕ) :
    plurigenus E X (n + 12) = plurigenus E X n :=
  (plurigenera_of_kodaira_zero_of_algebraicDimension_two d ha hk).2.2 n

example (M : MinimalModel E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 1) : IsProperlyEllipticSurface E M.Space := by
  rcases M.classification_of_algebraicDimension_two ha with ⟨h, _⟩ | ⟨h, _⟩ | h | ⟨h, _⟩
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · exact h.2
  · rw [hk] at h
    norm_num at h

example (hm : IsMinimalSurface E X) (ha : algebraicDimension E X = 2)
    (hk : kodairaDimension E X = 2) : IsSurfaceOfGeneralType E X := by
  rcases hm.classification_of_algebraicDimension_two ha with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | h
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · rw [hk] at h
    norm_num at h
  · exact h.2

end SurfaceClassification

section EnriquesKodaira

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (d : finrank ℂ E = 2) : ∃ M : MinimalModel E X, ∃ c, M.HasClass c :=
  (enriques_kodaira_classification (X := X) d).1

example (d : finrank ℂ E = 2) : ∃! c, ∀ M : MinimalModel E X, M.HasClass c :=
  (enriques_kodaira_classification (X := X) d).2.1

example (M : MinimalModel E X) : ∃! c, M.HasClass c :=
  M.existsUnique_hasClass

example (M N : MinimalModel E X) (c : SurfaceClass) : M.HasClass c ↔ N.HasClass c :=
  M.hasClass_iff N c

variable (M : MinimalModel E X)

example : IsRationalSurface E M.Space ↔ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 0 :=
  M.hasClass_iff_matches .rational

example : IsClassVII E M.Space ↔ kodairaDimension E X = ⊥ ∧ firstBettiNumber X = 1 :=
  M.hasClass_iff_matches .classVII

example : (∃ g : ℕ, 0 < g ∧ IsRuledSurface E M.Space g) ↔
    kodairaDimension E X = ⊥ ∧ 1 < firstBettiNumber X :=
  M.hasClass_iff_matches .ruled

example : IsEnriquesSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
    firstPluricanonicalDegree E X = 2 :=
  M.hasClass_iff_matches .enriques

example : IsBiellipticSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 2 :=
  M.hasClass_iff_matches .bielliptic

example : IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3 :=
  M.isPrimaryKodairaSurface_iff

example : IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1 :=
  M.isSecondaryKodairaSurface_iff

example : IsK3Surface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 0 ∧
    firstPluricanonicalDegree E X = 1 :=
  M.hasClass_iff_matches .k3

example : IsComplexTorus E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 4 :=
  M.hasClass_iff_matches .torus

example : IsProperlyEllipticSurface E M.Space ↔ kodairaDimension E X = 1 :=
  M.hasClass_iff_matches .properlyElliptic

example : IsSurfaceOfGeneralType E M.Space ↔ kodairaDimension E X = 2 :=
  M.hasClass_iff_matches .generalType

example (N : MinimalModel E X) (h : IsClassVII E M.Space) :
    ∃! φ : M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,E)⟯ N.Space, ∀ x, φ (M.projection x) = N.projection x :=
  (M.comparison_of_hasClass N (c := .classVII) h (by intro e; cases e) (by intro e; cases e)).2

example (N : MinimalModel E X) (hk : kodairaDimension E X = 2) : M.steps = N.steps :=
  (M.comparison_of_hasClass N ((M.hasClass_iff_matches .generalType).mpr hk)
    (by intro e; cases e) (by intro e; cases e)).1

end EnriquesKodaira

section
open Module
open scoped ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

example {g : ℕ} (h : IsRuledSurface E X g) : algebraicDimension E X = 2 :=
  h.algebraicDimension_eq_two

example {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] {p : M.Space → B}
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    firstBettiNumber X = ((2 * curveGenus B : ℕ) : ℕ∞) :=
  M.firstBettiNumber_eq_of_sphere h

example (h : M.HasClass c)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  M.table_columns_of_cases h h₀ hb

example (h : M.HasClass .kodaira)
    (h₀ : algebraicDimension E M.Space = 0 →
      IsClassVII E M.Space ∨ IsK3Surface E M.Space ∨ IsComplexTorus E M.Space)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    algebraicDimension E X = 1 :=
  (M.table_columns_of_cases h h₀ hb).1

example (h : M.HasClass .generalType)
    (hb : algebraicDimension E M.Space = 2 →
      firstBettiNumber M.Space = ((2 * Module.finrank ℂ (holomorphicCohomology E M.Space 1) : ℕ) : ℕ∞)) :
    ∃ q : ℕ, firstBettiNumber X = ((2 * q : ℕ) : ℕ∞) :=
  M.permitsFirstBettiNumber_of_periods h hb

example (h : M.HasClass .kodaira) :
    (firstBettiNumber X = 3 ∧ canonicalOrder E M.Space = 1) ∨
      (firstBettiNumber X = 1 ∧ (canonicalOrder E M.Space = 2 ∨
        canonicalOrder E M.Space = 3 ∨ canonicalOrder E M.Space = 4 ∨
        canonicalOrder E M.Space = 6)) :=
  M.permitsCanonicalOrder h

example (h : M.HasClass c) (hk : kodairaDimension E X = 0) (m : ℕ) :
    plurigenus E X m = if canonicalOrder E M.Space ∣ m then 1 else 0 :=
  (M.plurigenera_of_hasClass h hk).2.2 m

example (h : M.HasClass .enriques) (hn : M.steps ≠ 0) :
    canonicalOrder E X = 0 ∧ firstPluricanonicalDegree E X = 2 := by
  exact ⟨by rw [M.canonicalOrder_source_of_hasClass h]; simp [hn],
    (M.matches_of_hasClass h).2.2⟩

end

section
open scoped ENat
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}
example (h : M.HasClass c) :
    c.PermitsAlgebraicDimension (algebraicDimension E X) ∧
      c.PermitsFirstBettiNumber (firstBettiNumber X) ∧
      c.PermitsCanonicalOrder (firstBettiNumber X) (canonicalOrder E M.Space) :=
  M.table_columns h

example (h : M.HasClass .generalType) :
    ∃ q : ℕ, firstBettiNumber X = ((2 * q : ℕ) : ℕ∞) :=
  (M.table_columns h).2.1

example (h : M.HasClass .kodaira) : algebraicDimension E X = 1 :=
  (M.table_columns h).1
end

section
open TauCeti Module
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (h : IsClassVII E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ bettiNumber X 2 = 0 := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [← topologicalEulerChar_eq_eulerChar X]
  exact h.eulerChar_eq_zero_iff

example (hb : firstBettiNumber X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) + 2 ≤ eulerChar X :=
  M.steps_add_two_le_eulerChar_of_firstBettiNumber_zero hb

example :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X =
      canonicalSquare M.Space M.finrank + eulerChar M.Space := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
  rw [← topologicalEulerChar_eq_eulerChar X, ← topologicalEulerChar_eq_eulerChar M.Space]
  exact M.canonicalSquare_add_eulerChar

example (ho : Odd (firstBettiNumber X).toNat) {ι : Type*} (L : LineCocycle E X ι)
    (hp : 0 < L.intersectionNumber M.finrank L →
      ((2 * finrank ℂ (holomorphicCohomology E X 1) : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    L.intersectionNumber M.finrank L ≤ 0 :=
  L.self_nonpos_of_odd_of_periods ho hp

example (h : M.HasClass .properlyElliptic) :
    canonicalSquare X M.finrank = -(M.steps : ℤ) :=
  (M.canonicalSquare_zero_of_middle_class h (by simp) (by simp) (by simp) (by simp)).2

example (h : M.HasClass .generalType) : 0 < canonicalSquare M.Space M.finrank :=
  (M.canonicalSquare_pos_of_generalType h).1

example (h : HasTorusCover E X) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero d

example (h : IsSecondaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero

example (h : M.HasClass .bielliptic) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = M.steps :=
  M.eulerChar_eq_steps_of_bundle_classes (Or.inr (Or.inl h))

end

section
open TauCeti Module
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

example {g : ℕ} (h : IsRuledSurface E X g) :
    (canonicalLine E X).rationalFirstChern ≠ 0 :=
  h.canonical_rationalFirstChern_ne_zero

example (d : finrank ℂ E = 2) (h : IsSecondaryKodairaSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 :=
  vanishing_of_zero_euler_cases d (.inr (.inr (.inl (.inr h))))

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) :=
  zero_euler_iff_of_classes d hrows

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
      IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X :=
  zero_euler_kodaira_zero_iff_of_classes d hrows

example (d : finrank ℂ E = 2) (hrows : ∀ M : MinimalModel E X, ∃ c, M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (canonicalLine E X).rationalFirstChern = 0 ∧ eulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
      IsClassVII E X ∧ bettiNumber X 2 = 0 :=
  zero_euler_kodaira_bot_iff_of_classes d hrows

example (hc : M.HasClass c) (hk : kodairaDimension E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 :=
  M.eulerChar_zero_iff_of_kodaira_zero_of_hasClass hc hk

example (hc : M.HasClass c) (he : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
      eulerChar X = 0)
    (hk : kodairaDimension E X = 0) : 0 < canonicalOrder E X :=
  M.canonicalOrder_pos_of_euler_zero_of_hasClass hc he hk

end

section
open TauCeti Module LineCocycle CurveDivisor
open scoped TauCeti.ComplexManifold ENat RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (M : MinimalModel E X)

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} {L : LineCocycle E X ι}
    (hz : ((line (point b)).pullback h.1).intersectionNumber d L = 0) :
    ∃ D : LineCocycle ℂ B B, Nonempty ((D.pullback h.1).Iso L) :=
  h.exists_pullback_of_sphere_degree_zero d b hz

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) {ι : Type*} (L : LineCocycle E X ι)
    (hd : ((line (point b)).pullback h.1).intersectionNumber d L = -1) (q : ℕ) :
    Subsingleton (L.cohomology q) :=
  h.subsingleton_cohomology_of_sphere_degree_neg_one d b L hd q

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2)
    {ι : Type*} (D : LineCocycle ℂ B ι) (q : ℕ) :
    D.cohomology q ≃ₗ[ℂ] (D.pullback h.1).cohomology q :=
  h.spherePullbackCohomology d D q

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p)
    (d : finrank ℂ E = 2) (b : B) :
    ∃ A : LineCocycle E X X, ((line (point b)).pullback h.1).intersectionNumber d A = 1 :=
  h.exists_line_of_sphere_degree_one d b

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    bettiNumber X 2 = 2 :=
  h.secondBettiNumber_eq_two_of_sphere d

example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X d = 8 * (1 - (curveGenus B : ℤ)) ∧
      eulerChar X = 4 * (1 - (curveGenus B : ℤ)) :=
  ⟨h.canonicalSquare_of_sphere d,h.eulerChar_of_sphere d⟩

example (h : IsRuledSurface E X 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X h.1.dimension = 8 ∧ eulerChar X = 4 := by
  simpa using h.characteristic_numbers.2

example {g : ℕ} (h : IsRuledSurface E M.Space g) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 - (g : ℤ) ∧
      (bettiNumber X 2).toNat = 2 + M.steps ∧
      canonicalSquare X M.finrank = 8 * (1 - (g : ℤ)) - (M.steps : ℤ) ∧
      eulerChar X = 4 * (1 - (g : ℤ)) + M.steps :=
  M.numbers_of_ruled_model h

example (h : M.HasClass .ruled) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_ruled_class h

end

section
open TauCeti Module LineCocycle
open scoped TauCeti.ComplexManifold ENat

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

example [Nonempty X] {ι : Type} (L : LineCocycle E X ι) (V : ι → X → E)
    (d : finrank ℂ E = 2) (ht : L.IsTorsion)
    (hV : ∀ i x, x ∈ L.domain i → IsHolomorphicVectorFieldAt (V i) x)
    (hg : ∀ i j x, x ∈ L.domain i → x ∈ L.domain j →
      V j x = (L.factor i j x)⁻¹ • V i x)
    (hn : ∀ i x, x ∈ L.domain i → V i x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  L.eulerChar_eq_zero_of_twisted_field V d ht hV hg hn

example [CompactSpace B] [ConnectedSpace B] [Nontrivial B] (D : f.PeriodData) :
    structureEulerChar E X = 0 ↔ (D.R.power 12).IsTrivial :=
  D.euler_eq_zero_iff_twelfth_power

example (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  f.eulerChar_eq_zero_of_structureEulerChar_eq_zero hm hχ

example (hs : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 0 ∧ canonicalSquare X f.dimension = 0 ∧ eulerChar X = 0 :=
  f.numbers_of_smooth_supports hm hs

end

section
open TauCeti
open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X)

example (h : IsEllipticSurface E X) (hm : IsMinimalSurface E X)
    (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 :=
  h.eulerChar_eq_zero_of_structureEulerChar_eq_zero hm hχ

example (h : M.HasClass .properlyElliptic) (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) :=
  M.numbers_of_properlyElliptic_class h hχ

end

section
open TauCeti Module LineCocycle ProjectivePlane
open scoped TauCeti.ComplexManifold RiemannSphere ProjectivePlane ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (e : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane)
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (u : E ≃L[ℂ] ℂ × ℂ)

example : (hyperplane.pullback e.contMDiff).intersectionNumber d
    (hyperplane.pullback e.contMDiff) = 1 :=
  hyperplane_square e d

example : commonZeros (coordinate e 1) (coordinate e 2) = {pencilCenter e} :=
  commonZeros_coordinate e

example (c : ℂ) : IsEmbeddedRationalCurve E (pencilLine e 1 c) :=
  embedded_pencilLine e 1 c

example : IsEmbeddedRationalCurve E (pencilLine e 0 0) :=
  embedded_pencilLine e 0 0

example : ∃ p : PointBlowup u (pencilCenter e) → RiemannSphere,
    IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p ∧
      Function.Bijective (p ∘ PointBlowup.exceptional u (pencilCenter e)) :=
  exists_pointBlowup_ruling e u

example : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,ℂ × ℂ)) ProjectivePlane
          canonicalSquare ProjectivePlane surface.dimension = 9 ∧ eulerChar ProjectivePlane = 3 :=
  ProjectivePlane.characteristic_numbers.2.2.2

example : letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
          bettiNumber X 2 = 1 ∧ structureEulerChar E X = 1 ∧
            canonicalSquare X d = 9 ∧ eulerChar X = 3 :=
  (characteristic_numbers_of_plane e d).2

example (h : IsRationalSurface E X) : algebraicDimension E X = 2 :=
  h.algebraicDimension_eq_two

example (M : MinimalModel E X) (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    structureEulerChar E X = 1 ∧
      (((bettiNumber X 2).toNat = 1 + M.steps ∧
        canonicalSquare X M.finrank = 9 - (M.steps : ℤ) ∧ eulerChar X = 3 + (M.steps : ℤ)) ∨
       ((bettiNumber X 2).toNat = 2 + M.steps ∧
        canonicalSquare X M.finrank = 8 - (M.steps : ℤ) ∧ eulerChar X = 4 + (M.steps : ℤ))) :=
  M.numbers_of_plane_or_rational_model h

example (M : MinimalModel E X) (h : Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_plane_or_rational_model h

end

section ProjectivePlaneDoubleLine
open TauCeti Module LineCocycle ProjectivePlane
open scoped TauCeti.ComplexManifold ProjectivePlane

example :
    let e := Diffeomorph.refl 𝓘(ℂ,ℂ × ℂ) ProjectivePlane ∞
    let L := hyperplane.pullback e.contMDiff
    let s := coordinate e 1
    let d := ProjectivePlane.surface.dimension
    arithmeticGenus (L.tensorSections L s s) = 2 * arithmeticGenus s ∧
      2 * arithmeticGenus s - 2 = (canonicalLine (ℂ × ℂ) ProjectivePlane).intersectionNumber d L + 1 := by
  intro e L s d
  have hs : Dense {x | s.val x ≠ 0} := L.dense_nonzero (coordinate_ne_zero e 1)
  have hi : L.intersectionNumber d L = 1 := hyperplane_square e d
  have ha : arithmeticGenus (L.tensorSections L s s) =
      arithmeticGenus s + arithmeticGenus s + L.intersectionNumber d L - 1 :=
    arithmeticGenus_add d hs hs
  have hadj : 2 * arithmeticGenus s - 2 =
      (canonicalLine (ℂ × ℂ) ProjectivePlane).intersectionNumber d L + L.intersectionNumber d L :=
    arithmeticGenus_adjunction d hs
  rw [hi] at ha hadj
  constructor
  · omega
  · exact hadj

end ProjectivePlaneDoubleLine

section
open scoped ProjectivePlane TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X] (M : MinimalModel E X)

example (h : IsRationalSurface E X) :
    Nonempty (M.Space ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,ℂ × ℂ)⟯ ProjectivePlane) ∨ IsRuledSurface E M.Space 0 :=
  M.plane_or_ruling_of_rational_surface h

example (h : M.HasClass .rational) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X :=
  M.canonicalSquare_add_eulerChar_of_rational_class h

example (h : M.HasClass .rational) (hm : M.steps = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = 9 ∨ canonicalSquare X M.finrank = 8 := by
  rcases (M.numbers_of_rational_class h).2 with hp | hr
  · left
    simpa only [hm, Nat.cast_zero, sub_zero] using hp.2.1
  · right
    simpa only [hm, Nat.cast_zero, sub_zero] using hr.2.1

end


section
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example {ι : Type} (L : LineCocycle E X ι) (d : finrank ℂ E = 2)
    (h : Odd (firstBettiNumber X).toNat) :
    L.intersectionNumber d L ≤ 0 :=
  L.self_nonpos_of_odd h

example (h : IsClassVII E X) : canonicalSquare X h.1.dimension ≤ 0 :=
  h.canonicalSquare_nonpos

example (M : MinimalModel E X) (h : M.HasClass .classVII) :
    canonicalSquare X M.finrank ≤ -(M.steps : ℤ) :=
  M.canonicalSquare_le_neg_steps_of_classVII h

example (d : finrank ℂ E = 2) :
    (canonicalLine E X).rationalFirstChern = 0 ∧ topologicalEulerChar X = 0 ∧ kodairaDimension E X ≤ 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X ∨
      (IsClassVII E X ∧ bettiNumber X 2 = 0) :=
  zero_euler_iff d

example (d : finrank ℂ E = 2) :
    topologicalEulerChar X = 0 ∧ kodairaDimension E X = 0 ↔
    IsComplexTorus E X ∨ IsBiellipticSurface E X ∨ IsKodairaSurface E X :=
  zero_euler_kodaira_zero_iff d

example (d : finrank ℂ E = 2) :
    (canonicalLine E X).rationalFirstChern = 0 ∧ topologicalEulerChar X = 0 ∧ kodairaDimension E X = ⊥ ↔
    IsClassVII E X ∧ bettiNumber X 2 = 0 :=
  zero_euler_kodaira_bot_iff d

example (d : finrank ℂ E = 2) (hk : kodairaDimension E X = 0) :
    topologicalEulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 :=
  eulerChar_zero_iff_of_kodaira_zero d hk
end


section
open Module LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) [Nontrivial B]
  (S : Set B) [Fintype S] {ι : Type*} (R : LineCocycle ℂ B ι)
  (hm : IsRelativelyMinimal E p)

example {J : Type} [Fintype J] {κ : J → Type} (L : ∀ j, LineCocycle E X (κ j))
    (m : J → ℕ) :
    (weightedTensor L m).intersectionNumber f.dimension (R.pullback f.holomorphic) =
      ∑ j, (m j : ℤ) * (L j).intersectionNumber f.dimension (R.pullback f.holomorphic) :=
  intersectionNumber_weightedTensor_left f.dimension L m _

example (b : B) : (fiberExcessLine f.holomorphic f.surjective b).intersectionNumber
    f.dimension (fiberExcessLine f.holomorphic f.surjective b) ≤ 0 :=
  fiberExcess_square_nonpos f.holomorphic f.surjective b f.dimension

example : (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) =
    -(verticalExcessLine f.holomorphic f.surjective S).intersectionNumber f.dimension
      (verticalExcessLine f.holomorphic f.surjective S) :=
  f.vertical_pairing S R hm

example : 0 ≤ (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  f.vertical_pairing_nonneg S R hm

example : (f.saturatedVerticalLine S R).intersectionNumber f.dimension
      ((f.saturatedVerticalLine S R).homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ↔
      ∀ x, (verticalExcessSection f.holomorphic f.surjective S).val x ≠ 0 :=
  f.vertical_pairing_eq_zero_iff S R hm

end

section
open Module LineCocycle IsManifold

variable {E X J : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [DecidableEq J] (s : Finset J) (c : J → X → ℂ) (n : J → ℕ) (x : X)

example (y : X) (hy : y ∈ (chartAt E x).source)
    (hc : ∀ i ∈ s, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (c i) y) :
    chartDifferential E ℂ (fun z ↦ ∏ i ∈ s, c i z ^ (n i + 1)) x y =
    (∏ i ∈ s, c i y ^ n i) • reducedProductDifferential s c n x y :=
  chartDifferential_reducedProduct n hy hc

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (a h : X → ℂ) (k : ℕ) (i : J)
    (hi : i ∈ s) (hz : c i x = 0) (ho : ∀ j ∈ s, j ≠ i → c j x ≠ 0)
    (hd : Function.Surjective (modelDifferential E ℂ (c i) x)) (ha : a x ≠ 0) (hh : h x ≠ 0) :
    reducedSurfaceVector s c n e a h k x x ≠ 0 :=
  reducedSurfaceVector_ne_zero n e hi hz ho hd ha hh k

end

section
open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

example (x : X) (hx : x ∈ hypersurfaceRegularLocus E {y | s.val y = 0}) :
    ∃ i, D.componentEquation x i x = 0 ∧ (∀ j, j ≠ i → D.componentEquation x j x ≠ 0) ∧
      Function.Surjective (modelDifferential E ℂ (D.componentEquation x i) x) :=
  D.exists_simple_componentEquation hx

end

section
open Filter LineCocycle
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Function.Surjective p)
  {κ : Type*} (R : LineCocycle ℂ B κ)
  (U : ((R.homLine (canonicalLine ℂ B)).pullback hp).Hom (canonicalLine E X))
  (hU : IsPrimitiveCorrection hp hs U) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (S : Set B) [Fintype S]
  (hr : ∀ b, b ∉ S → ∀ y, p y = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p y))

example {x : X} {i : κ} (hi : p x ∈ R.domain i) :
    let A := verticalExcessLine hp hs S
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      ((p x ∈ S → x ∈ hypersurfaceRegularLocus E (p ⁻¹' {p x})) → W x ≠ 0) ∧
      ∀ᶠ y in 𝓝 x, U.val y ≠ 0 →
        A.coeff (verticalExcessSection hp hs S).val (A.indexAt x) y • W y =
          chartVelocity (verticalField hp hs R U hU e i) x y :=
  exists_verticalExcess_extension hp hs R U hU e S hr hi

end

section
open Module LineCocycle IsManifold Filter Function
open scoped Topology

variable {E X ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  (L : LineCocycle E X ι) {D : Set X}
  [FiniteDimensional ℂ E]

example (hD : Dense D) (Z : X → E)
    (h : ∀ x, ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧ W x ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ D →
        W y = L.factor (L.indexAt x) (L.indexAt y) y • chartVelocity Z x y) :
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      (∀ x, V x ≠ 0) ∧ (∀ x ∈ D, V x = Z x) :=
  L.exists_tangent_map_of_chart_extensions hD Z (fun _ w ↦ w ≠ 0) h

end

section
open Module LineCocycle IsManifold Filter Function
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p)
  (hm : IsRelativelyMinimal E p)

example [Nontrivial B] (S : Set B) [Fintype S] :
    {x | p x ∈ S ∧ x ∉ hypersurfaceRegularLocus E (p ⁻¹' {p x})}.Finite :=
  finite_singular_fiber_supports f.holomorphic f.surjective S f.dimension

example : ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      0 ≤ L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      (structureEulerChar E X = 0 ↔
        L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) :=
  f.exists_vertical_euler_test hm

example (hχ : 0 < structureEulerChar E X) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (0 < L.intersectionNumber f.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∨
        ∃ x, V x = 0) := by
  obtain ⟨ι,L,V,hV,hf,hp,he⟩ := f.exists_vertical_euler_test hm
  refine ⟨ι,L,V,hV,hf,or_iff_not_imp_left.mpr fun h ↦ ?_⟩
  by_contra hn
  exact hχ.ne' (he.mpr ⟨le_antisymm (not_lt.mp h) hp,fun x hx ↦ hn ⟨x,hx⟩⟩)

end

section
open Module TauCeti CanonicalRoot
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (a : CanonicalRoot s hn hs)

example (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsK3Surface E M.Space ↔ canonicalOrder E M.Space = 1 ∧ eulerChar M.Space ≠ 0 :=
  M.k3_iff_of_hasClass hc

example (M : MinimalModel E X) {c : SurfaceClass} (hc : M.HasClass c) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    IsEnriquesSurface E M.Space ↔ canonicalOrder E M.Space = 2 ∧ eulerChar M.Space ≠ 0 :=
  M.enriques_iff_of_hasClass hc

example (h : IsEnriquesSurface E X) :
    ∃ (s : canonicalPower E X (2 : ℕ)) (hs : ∀ x, s.val x ≠ 0),
      Nonempty (CanonicalRoot s (by decide : 0 < 2) hs) :=
  h.exists_double_root

example (h : IsEnriquesSurface E X)
    {s₁₂ : canonicalPower E X (12 : ℕ)} {h₁₂ : ∀ x, s₁₂.val x ≠ 0}
    (b : CanonicalRoot s₁₂ (by decide : 0 < 12) h₁₂) (x : X) :
    Nat.card {y : component b // componentBase b y = x} = 2 :=
  b.card_fiber_enriques h x

example (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (component a)
    eulerChar (component a) = 24 ↔ bettiNumber X 2 = 10 :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    have he := h.eulerChar_eq_twelve_iff
    rw [topologicalEulerChar_eq_eulerChar] at he
    exact (a.eulerChar_component_eq_twentyFour_iff h).trans he

example (h : IsEnriquesSurface E X)
    (hrows : ∀ M : MinimalModel E (component a), ∃ c, M.HasClass c) :
    IsK3Surface E (component a) ∧
      bettiNumber (component a) 2 = 2 * bettiNumber X 2 + 2 := by
  have hk := a.k3_component_of_classes h hrows
  exact ⟨hk,a.secondBetti_component_of_k3 h hk⟩

example (h : IsK3Surface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 24 ↔ bettiNumber X 2 = 22 :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using h.eulerChar_eq_twentyFour_iff

end

section
open TauCeti Module Function Singular LineCocycle

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {ι κ : Type*} {p : X → Y}
  (L : LineCocycle F Y ι) (P : LineCocycle F Y κ)

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    (L.pullback φ.contMDiff).intersectionNumber hE (P.pullback φ.contMDiff) =
      L.intersectionNumber hF P :=
  intersectionNumber_pullback_diffeomorph hE hF φ L P

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    canonicalSquare X hE = canonicalSquare Y hF :=
  canonicalSquare_diffeomorph hE hF φ

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    ((canonicalLine F Y).pullback φ.contMDiff).Iso (canonicalLine E X) :=
  jacobianIsoOfEquiv (LinearEquiv.ofFinrankEq _ _ (hF.trans hE.symm)) φ.isLocalDiffeomorph

example (e : F ≃ₗ[ℂ] E) (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (m : ℤ) :
    (((canonicalLine F Y).power m).pullback hp.contMDiff).Iso ((canonicalLine E X).power m) :=
  (jacobianIsoOfEquiv e hp).power m

variable [ConnectedSpace Y]

example (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) {y : Y} (hy : (p ⁻¹' {y}).Finite)
    (hd : ∀ x, p x = y → Bijective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ,F) p x)) :
    (L.pullback hp).intersectionNumber hE (P.pullback hp) =
      (p ⁻¹' {y}).ncard * L.intersectionNumber hF P :=
  intersectionNumber_pullback_of_regular_fiber hE hF hp hy hd L P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    (hc : ∀ y, Nat.card {x : X // p x = y} = 2) :
    (L.pullback hp.contMDiff).intersectionNumber hE (P.pullback hp.contMDiff) =
      2 * L.intersectionNumber hF P := by
  simpa using intersectionNumber_pullback_of_localDiffeomorph hE hF hp (by decide : 0 < 2) hc L P

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    canonicalSquare X hE = n * canonicalSquare Y hF :=
  canonicalSquare_of_localDiffeomorph hE hF hp hn hc

end

section TwistedEuler

open scoped TauCeti.ComplexManifold ENat

variable {E X B ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] (L : LineCocycle E X ι) (d : finrank ℂ E = 2)
  (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y) (hv : SurfaceIndex.HolomorphicField L V)

include hv in
example (hf : {y | V y = 0}.Finite) {x : X} (hx : V x = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) < eulerChar X := by
  obtain ⟨hle,heq⟩ := L.twisted_euler_bound d V hv hf
  exact lt_of_le_of_ne hle (fun h ↦ heq.mp h x hx)

include hv in
example (hn : ∀ x, V x ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = -L.intersectionNumber d (canonicalLine E X) - L.intersectionNumber d L := by
  have hf : {y | V y = 0}.Finite := Set.finite_empty.subset fun y hy ↦ False.elim (hn y hy)
  have he := ((L.twisted_euler_bound d V hv hf).2.mpr hn).symm
  rwa [LineCocycle.intersectionNumber_homLine_right, LineCocycle.intersectionNumber_power_right,
    neg_one_mul] at he

variable [ConnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}

example (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X :=
  (f.eulerChar_nonneg_and_eq_zero_iff hm).1

example (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
    (b : B) (h : ¬ IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  (f.eulerChar_pos_iff_singular_support hm).2 ⟨b,h⟩

example (M : MinimalModel E X) (h : M.HasClass .properlyElliptic)
    (he : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = (M.steps : ℤ) :=
  (M.eulerChar_of_properlyElliptic_class h).2.mpr he

example (M : MinimalModel E X) (hk : IsK3Surface E M.Space) :
    canonicalOrder E M.Space = 1 :=
  (M.k3_iff.mp hk).1

example (M : MinimalModel E X) (he : IsEnriquesSurface E M.Space) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    eulerChar M.Space ≠ 0 :=
  (M.enriques_iff.mp he).2

example (h : IsEnriquesSurface E X)
    {n : ℕ} {s : canonicalPower E X n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
    (a : CanonicalRoot s hn hs) (hk : bettiNumber (CanonicalRoot.component a) 2 = 22) :
    bettiNumber X 2 = 10 := by
  rw [a.secondBetti_component_enriques h] at hk
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  rw [← ENat.natCast_toNat (bettiNumber_ne_top_of_finiteCW X 2)] at hk ⊢
  have hk' : 2 * (bettiNumber X 2).toNat + 2 = 22 := by exact_mod_cast hk
  exact_mod_cast (show (bettiNumber X 2).toNat = 10 by omega)

example (h : IsEnriquesSurface E X) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace E Y)
      (_ : IsManifold 𝓘(ℂ,E) ∞ Y) (π : Y → X),
      IsK3Surface E Y ∧ IsCoveringMap π ∧ ∀ x, Nat.card {y : Y // π y = x} = 2 := by
  obtain ⟨Y,t,c,m,π,hk,hc,_,_,hd⟩ := h.exists_k3_double_cover
  exact ⟨Y,t,c,m,π,hk,hc,hd⟩

end TwistedEuler

section
open TauCeti Module LineCocycle

open scoped TauCeti.ComplexManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ,F) ∞ Y]
  [T2Space X] [T2Space Y] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
  (hE : finrank ℂ E = 2) (hF : finrank ℂ F = 2)
  [CompactSpace X] [CompactSpace Y]
  {p : X → Y}

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) (e : F ≃ₗ[ℂ] E)
    (s : canonicalPower F Y (-1)) (x : X) :
    (canonicalPowerEquivOfDiffeomorph φ e (-1) s).val x =
      LinearMap.det (e.toLinearMap.comp (modelDifferential E F φ x)) ^ (-1 : ℤ) * s.val (φ x) :=
  canonicalPowerEquivOfDiffeomorph_apply φ e _ s x

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) {ι : Type*} (L : LineCocycle F Y ι) :
    orderOf (L.pullback φ.contMDiff).picardClass = orderOf L.picardClass ∧
      (L.pullback φ.contMDiff).holomorphicEulerChar = L.holomorphicEulerChar :=
  ⟨L.orderOf_pullback_diffeomorph φ, L.holomorphicEulerChar_pullback_diffeomorph φ⟩

example (hφ : Nonempty (X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y)) :
    canonicalSquare X hE + topologicalEulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + topologicalEulerChar Y = 12 * structureEulerChar F Y :=
  noether_eq_iff_of_diffeomorph hE hF hφ

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    canonicalSquare X hE + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + eulerChar Y = 12 * structureEulerChar F Y :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    rw [← topologicalEulerChar_eq_eulerChar X, ← topologicalEulerChar_eq_eulerChar Y]
    exact noether_eq_iff_of_diffeomorph hE hF ⟨φ⟩

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) (hc : ∀ y, Nat.card {x : X // p x = y} = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
    eulerChar X = 2 * eulerChar Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,F)) Y
  rw [← topologicalEulerChar_eq_eulerChar X, ← topologicalEulerChar_eq_eulerChar Y]
  simpa using eulerChar_of_localDiffeomorph hp (by decide : 0 < 2) hc

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n) :
    topologicalEulerChar X = n * topologicalEulerChar Y :=
  eulerChar_of_localDiffeomorph hp hn hc

variable [ConnectedSpace X] [ConnectedSpace Y]

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] [ConnectedSpace X] in
example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
    {n : ℕ} (hn : 0 < n) (hc : ∀ y, Nat.card {x : X // p x = y} = n)
    (hχ : structureEulerChar E X = n * structureEulerChar F Y) :
    canonicalSquare X hE + topologicalEulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare Y hF + topologicalEulerChar Y = 12 * structureEulerChar F Y :=
  noether_eq_iff_of_localDiffeomorph hE hF hp hn hc hχ

example (φ : X ≃ₘ⟮𝓘(ℂ,E),𝓘(ℂ,F)⟯ Y) :
    canonicalOrder E X = canonicalOrder F Y ∧
      (∀ m, plurigenus E X m = plurigenus F Y m) ∧ kodairaDimension E X = kodairaDimension F Y :=
  ⟨canonicalOrder_diffeomorph φ, plurigenus_diffeomorph φ, kodairaDimension_diffeomorph φ⟩

example (h : ∀ n, plurigenus E X (2 * n) ≤ plurigenus F Y (12 * n)) :
    kodairaDimension E X ≤ kodairaDimension F Y :=
  kodairaDimension_le_of_plurigenus_le_multiples (by decide : 0 < 2) (by decide : 0 < 12) h

example (hp : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p) :
    kodairaDimension E X = kodairaDimension F Y :=
  kodairaDimension_of_localDiffeomorph_models hp

example (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    canonicalSquare X M.finrank + eulerChar X = 12 * structureEulerChar E X ↔
      canonicalSquare M.Space M.finrank + eulerChar M.Space = 12 * structureEulerChar E M.Space :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space
    rw [← topologicalEulerChar_eq_eulerChar X, ← topologicalEulerChar_eq_eulerChar M.Space]
    exact M.noether_eq_iff

end

section
open TauCeti Module LineCocycle
open scoped TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X]
  {ι : Type*} {L : LineCocycle E X ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}
  (d : finrank ℂ E = 2)
  [ConnectedSpace X]

example (ha : algebraicDimension E X = 2) :
    structureEulerChar E (L.Root s hn hs) = n * structureEulerChar E X :=
  Root.structureEulerChar_eq_mul_of_algebraicDimension_two d ha

example (ha : algebraicDimension E X = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare (L.Root s hn hs) d + eulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    rw [← topologicalEulerChar_eq_eulerChar (L.Root s hn hs),
      ← topologicalEulerChar_eq_eulerChar X]
    exact Root.noether_eq_iff_of_algebraicDimension_two d ha

example (hL : L.firstChern = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare (L.Root s hn hs) d + eulerChar (L.Root s hn hs) =
        12 * structureEulerChar E (L.Root s hn hs) ↔
      canonicalSquare X d + eulerChar X = 12 * structureEulerChar E X :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) (L.Root s hn hs)
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    rw [← topologicalEulerChar_eq_eulerChar (L.Root s hn hs),
      ← topologicalEulerChar_eq_eulerChar X]
    exact Root.noether_eq_iff_of_firstChern_eq_zero d hL

end

section
open LineCocycle Module CurveDivisor Function

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {L : LineCocycle E X ι} {s : L.sections}
  (D : IsCompactDivisor s) [Fintype ↥(divisorComponents s)]

example (i : ↥(divisorComponents s)) (hi : D.weight i = 3) :
    D.ramificationWeight i = 2 := by
  have := D.ramificationWeight_succ i
  omega

example (h : D.multiplicity = 1) (i : ↥(divisorComponents s)) :
    D.ramificationWeight i = D.primitiveExcess i := by
  rw [D.ramificationWeight_eq (by omega),h]
  simp

end

section
open LineCocycle Module CurveDivisor Function

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] [CompactSpace B] [ConnectedSpace B] (d : finrank ℂ E = 2)
  (hK : (canonicalLine E X).IsNefOnCurves d)

example (b : B) : (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) ≤ 0 :=
  fiberRamification_square_nonpos hp hs b d

example (x : X) (hx : p x ∉ S) : (verticalRamificationSection hp hs S).val x ≠ 0 :=
  verticalRamificationSection_ne_zero hp hs S hx

example (b : B) (hc : IsConnected (p ⁻¹' {b}))
    (hk : (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≠ 0)
    (x : X) (hx : (fiberRamificationSection hp hs b).val x = 0) :
    0 < (canonicalLine E X).intersectionNumber d (fiberRamificationLine hp hs b) -
      (fiberRamificationLine hp hs b).intersectionNumber d (fiberRamificationLine hp hs b) := by
  exact (fiberRamification_nonneg hp hs d hK b).lt_of_ne
    fun h ↦ (fiberRamification_eq_zero_iff hp hs d hK b hc hk).mp h.symm x hx

example (b : B) :
    let T := relativeTangentLine hp hs S
    (2 * (curveGenus B : ℤ) - 2) *
      (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≤
      T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  relativeTangent_pairing_ge hp hs S d hK b

example (b : B) (hb : curveGenus B = 2)
    (hf : arithmeticGenus (fiberDivisorSection hp b) = 3) :
    let T := relativeTangentLine hp hs S
    8 ≤ T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  have h := relativeTangent_pairing_ge_genera hp hs S d hK b
  rw [hb, hf] at h
  exact h

example (b : B) (hb : curveGenus B = 1) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
    (hk : ∀ b, (canonicalLine E X).intersectionNumber d ((line (point b)).pullback hp) ≠ 0) :
    let T := relativeTangentLine hp hs S
    T.intersectionNumber d (T.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ↔
      ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0 := by
  have h := relativeTangent_pairing_eq_iff hp hs S d hK b hc hk
  rw [hb] at h
  norm_num at h
  exact h

end

section
open Module Function IsManifold LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p) (S : Set B) [Fintype S]
  [T2Space X] (hS : S = p '' {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}) (d : finrank ℂ E = 2)
  (e : E ≃ₗ[ℂ] ℂ × ℂ)

include hs in
example (x : X) :
    let R := fiberRamificationLine hp hs (p x)
    ∃ W : X → E, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ W x ∧
      R.coeff (fiberRamificationSection hp hs (p x)).val (R.indexAt x) x • W x =
        surfaceVector e (modelDifferential E ℂ p x) := by
  obtain ⟨W,hW,_,he⟩ := exists_fiberRamification_cancellation hp hs e x
  exact ⟨W,hW,he.self_of_nhds.trans (relativeDifferential_self hp e x)⟩

include hS e in
example :
    let L := relativeTangentLine hp hs S
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      ∀ x, (verticalRamificationSection hp hs S).val x • (V x : E) =
        surfaceVector e (modelDifferential E ℂ p x) := by
  obtain ⟨V,hV,_,he⟩ := exists_relativeTangent_map hp hs S e hS
  exact ⟨V,hV,he⟩

include hS d in
example (h : ∀ x, (verticalRamificationSection hp hs S).val x ≠ 0) :
    {x | ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)}.Finite := by
  obtain ⟨V,_,hf,he,_⟩ := exists_relativeTangent_finite_zeros hp hs S hS d
  exact hf.subset fun x hx ↦ Classical.byContradiction fun hv ↦ hx ((he x).mpr ⟨h x,hv⟩)

include hS d in
example (x : X) (hx : (verticalRamificationSection hp hs S).val x = 0) :
    ¬ Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x) := by
  obtain ⟨_,_,_,he,_⟩ := exists_relativeTangent_finite_zeros hp hs S hS d
  exact fun h ↦ ((he x).mp h).1 hx

end

section
open Module Function IsManifold LineCocycle CurveDivisor

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)
  (b : B) (d : finrank ℂ E = 2) (hK : (canonicalLine E X).IsNefOnCurves d)

include hs hK in
example :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      (2 * (curveGenus B : ℤ) - 2) * (2 * arithmeticGenus (fiberDivisorSection hp b) - 2) ≤
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,L,V,hV,hf,hle,_⟩ := exists_relativeTangent_euler_test hp hs d hK b
  exact ⟨ι,L,V,hV,hf,hle⟩

include hp hs h

example (hg : 2 ≤ curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,L,V,hV,hf,hle,_⟩ := hm.exists_generalType_fibration_test hp hs h (by omega)
  exact ⟨ι,L,V,hV,hf,by omega⟩

example (hg : curveGenus B = 1) (hc : ∀ b, IsConnected (p ⁻¹' {b})) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      0 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧ ∀ x, V x ≠ 0) ↔
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) := by
  obtain ⟨ι,L,V,hV,hf,hle,he⟩ := hm.exists_generalType_fibration_test hp hs h (by omega)
  exact ⟨ι,L,V,hV,hf,by omega,he hc hg⟩

end

section
open Module Function IsManifold LineCocycle holomorphicOneForms

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type} {D : LineCocycle E X ι} {s : D.sections}
  {α β : holomorphicOneForms E X}
  (b : Basis (Fin 2) ℂ E) (d : finrank ℂ E = 2)

example (h : DividesForm s α) (hx : Dense {x | s.val x ≠ 0}) :
    DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) :=
  h.divides_wedge hx b β

example (h : DividesForm s α) {x : X} (hx : s.val x = 0) : α.val x = 0 :=
  h.zero x hx

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (h : DividesForm s α) (hx : Dense {x | s.val x ≠ 0}) :
    ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap := by
  obtain ⟨V,_,hv⟩ := h.exists_tangent_map e hx
  exact ⟨V,hv⟩

example {V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y}
    (hV : (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ D.factor (D.indexAt x) (D.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x)) :
    IsAnalyticSubset E {x | V x = 0} :=
  D.isAnalyticSubset_tangent_map hV

variable [T2Space X]

example (T : IsCompactDivisor s) {Z : Set X} (hZ : IsAnalyticSubset E Z)
    (hs : Z ⊆ {x | s.val x = 0}) (hn : ∀ C : ↥(divisorComponents s), ¬ C.val ⊆ Z) :
    Z.Finite :=
  T.finite_analytic_subset d hZ hs hn

example (e : E ≃ₗ[ℂ] ℂ × ℂ) (T : IsCompactDivisor (L := (canonicalLine E X).power 1) (wedge b α β)) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), Dense {x | s.val x ≠ 0} ∧
      DividesForm s α ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧ ∀ x : X, s.val x • (V x : E) = surfaceVector e (α.val x).toLinearMap :=
  exists_saturated_map e d T

variable [CompactSpace X] [ConnectedSpace X]

example (h : wedge b α β ≠ 0) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      (∀ x, s.val x = 0 → α.val x = 0) ∧
      DividesSection (K := (canonicalLine E X).power 1) s (wedge b α β) ∧
      let L := ((canonicalLine E X).power (-1 : ℤ)).tensor D
      ∃ V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y, (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
        {x | V x = 0}.Finite ∧
        L.intersectionNumber d (L.homLine ((canonicalLine E X).power (-1 : ℤ))) =
          (canonicalLine E X).intersectionNumber d D - D.intersectionNumber d D ∧
        ∀ x, α.val x = 0 ↔ s.val x = 0 ∨ V x = 0 :=
  exists_divisor_tangent_map d b h

example (h : wedge b α β ≠ 0) :
    ∃ (ι : Type) (D : LineCocycle E X ι) (s : D.sections), s ≠ 0 ∧
      ∃ Z : Set X, Z.Finite ∧ {x | α.val x = 0} = {x | s.val x = 0} ∪ Z := by
  obtain ⟨ι,D,s,hs,_,_,V,_,hf,_,hz⟩ := exists_divisor_tangent_map d b h
  exact ⟨ι,D,s,hs,_,hf,Set.ext hz⟩

end

section
open Module Function IsManifold holomorphicOneForms
open scoped ENat

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {α β : holomorphicOneForms E X} (e : Basis (Fin 2) ℂ E)

example (h : wedge e α β ≠ 0) (hK : ¬ ((canonicalLine E X).power 1).IsTrivial) :
    ∃ (a b : ℂ) (γ : holomorphicOneForms E X),
      (∃ x, (a • α + b • β).val x = 0) ∧ wedge e (a • α + b • β) γ ≠ 0 :=
  exists_zero_combination e h hK

variable [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (h : IsSurfaceOfGeneralType E X) :
    ¬ ((canonicalLine E X).power 12).IsTrivial :=
  h.not_isTrivial_canonical_power (m := 12) (by decide)

example (h : IsSurfaceOfGeneralType E X) {q : ℕ} (hq : finrank ℂ (holomorphicCohomology E X 1) = q) (i : Fin q)
    (hb : ((2 * q : ℕ) : ℕ∞) ≤ firstBettiNumber X) :
    (∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p ∧
      Surjective p ∧ IsOpenMap p ∧ (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = q) ∨
    ∃ (P : Basis (Fin (2 * q)) ℝ (Fin q → ℂ))
        (D : LatticePrimitives E X (Submodule.span ℤ (range P))), LinearIndependent ℂ D.forms ∧
        ∃ (j : Fin q) (a b : ℂ) (γ : holomorphicOneForms E X),
          (∃ x, (a • D.forms i + b • D.forms j).val x = 0) ∧
          holomorphicOneForms.wedge e (a • D.forms i + b • D.forms j) γ ≠ 0 :=
  h.period_alternative e hq i hb

end

section
open Module Function IsManifold

variable {E X J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {L : Submodule ℤ (J → ℂ)}
  (D : LatticePrimitives E X L)
  [Fintype J] [DiscreteTopology L]
  [FiniteDimensional ℂ E] [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [IsZLattice ℝ L]

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (q : X → C), ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q ∧
      Surjective q ∧ IsOpenMap q ∧ (∀ c, IsConnected (q ⁻¹' {c})) ∧
      Fintype.card J ≤ curveGenus C ∧ ∃ A : LatticePrimitives ℂ C L,
        A.periodMap ∘ q = D.periodMap ∧ LinearIndependent ℂ A.forms :=
  D.exists_period_curve_of_wedge_zero e hi i hz

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) :
    ∃ (ι : Type) (T : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ T.factor (T.indexAt x) (T.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (Fintype.card J : ℤ) - 4 ≤ T.intersectionNumber hm.dimension (T.homLine ((canonicalLine E X).power (-1 : ℤ))) :=
  D.exists_tangent_test_of_wedge_zero e hi i hz hm h

example (e : Basis (Fin 2) ℂ E) (hi : LinearIndependent ℂ D.forms)
    (i : J) (hz : ∀ j, holomorphicOneForms.wedge e (D.forms i) (D.forms j) = 0)
    (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X) (hJ : 2 ≤ Fintype.card J) :
    ∃ (ι : Type) (T : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ T.factor (T.indexAt x) (T.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧ 0 < T.intersectionNumber hm.dimension
        (T.homLine ((canonicalLine E X).power (-1 : ℤ))) := by
  obtain ⟨ι,T,V,hV,hf,ht⟩ := D.exists_tangent_test_of_wedge_zero e hi i hz hm h
  exact ⟨ι,T,V,hV,hf,by omega⟩

end

section
open Module TauCeti Function IsManifold

variable {B C : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  [TopologicalSpace C] [ChartedSpace ℂ C] [IsManifold 𝓘(ℂ) ∞ C]
  [T2Space C] [CompactSpace C] [ConnectedSpace C]
  {r : C → B} (hr : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ r) (hs : Surjective r) (hb : curveGenus B = 1)

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {q : X → C} (hq : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ q) (hqs : Surjective q)

include hr hs hb hq hqs in
example :
    (∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (r ∘ q) x)) ↔
      curveGenus C = 1 ∧ ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) q x) :=
  surjective_mfderiv_comp_iff_genus_one hr hs hb hq hqs

end

section
open Module TauCeti Function IsManifold
open scoped ENat TauCeti.ComplexManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [ConnectedSpace X]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [Nontrivial B] (hs : Surjective p)
  [T2Space X] [CompactSpace B] [ConnectedSpace B]
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs hm h in
example (hg : 0 < curveGenus B) :
    ∃ (ι : Type) (L : LineCocycle E X ι) (V : ∀ y : X, TangentSpace 𝓘(ℂ,E) y),
      (∀ x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ,E) ∞
      (fun y ↦ L.factor (L.indexAt x) (L.indexAt y) y •
        modelDifferential E E (chartAt E x) y (V y)) x) ∧
      {x | V x = 0}.Finite ∧
      4 * (curveGenus B : ℤ) - 4 ≤ L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) ∧
      ((L.intersectionNumber hm.dimension (L.homLine ((canonicalLine E X).power (-1 : ℤ))) = 0 ∧
        ∀ x, V x ≠ 0) ↔ curveGenus B = 1 ∧
        ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :=
  hm.exists_generalType_stein_test hp hs h hg

include hp hs h in
example : 2 ≤ bettiNumber X 2 :=
  h.two_le_secondBetti_of_surjective hp hs

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    3 ≤ eulerChar X :=
  hm.three_le_eulerChar_of_irregularity_zero h hq

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) = 1)
    (hb : 2 ≤ firstBettiNumber X) :
    ∃ (C : Type) (_ : TopologicalSpace C) (_ : ChartedSpace ℂ C)
      (_ : IsManifold 𝓘(ℂ) ∞ C) (_ : T2Space C) (_ : CompactSpace C)
      (_ : ConnectedSpace C) (_ : Nontrivial C) (p : X → C)
      (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p), Surjective p ∧ IsOpenMap p ∧
      (∀ c, IsConnected (p ⁻¹' {c})) ∧ curveGenus C = 1 ∧
      (∀ c, 2 ≤ LineCocycle.arithmeticGenus (fiberDivisorSection hp c)) ∧
      ∀ (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : C)
        (hr : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
        2 ≤ (regularFiberAtlas e hp c hr).genus :=
  h.exists_high_genus_fibration hq hb

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 ≤ eulerChar X :=
  hm.eulerChar_nonneg_of_small_irregularity h hq

include hm h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → eulerChar X = 0 ∧ firstBettiNumber X = 2 ∧ bettiNumber X 2 = 2 := by
  intro he
  rcases hm.small_irregularity_euler_alternative h hq with hx|⟨hx,_,ha,hb,_⟩
  · exact (he.not_gt hx).elim
  · exact ⟨hx,ha,hb⟩

end

section
open Module TauCeti Function TopologicalSpace
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {Y : Type} [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ,E) ∞ Y]
  [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {r : Y → X}
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : Y → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hg : 0 < curveGenus B) (hr : IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ r)
  (h : IsSurfaceOfGeneralType E X)

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) (M : MinimalModel E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) ≤ eulerChar X :=
  M.steps_le_eulerChar_of_generalType h hq

include h in
example (hq : finrank ℂ (holomorphicCohomology E X 1) ≤ 1) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → IsMinimalSurface E X := by
  intro he
  exact ((h.small_irregularity_euler_alternative hq).resolve_left he.not_gt).2.1

include h hr in
example : IsSurfaceOfGeneralType E Y :=
  h.of_surjective hr.contMDiff (surjective_of_compact_localDiffeomorph hr)

include hp hs hc in
example (s : integralFirstSections (⟨p,hp.continuous⟩ : C(Y,B)) ⊤) (hn : s ≠ 0) :
    curveGenus B < finrank ℂ (holomorphicCohomology E Y 1) :=
  curveGenus_lt_irregularity_of_integral_section hp hs hc s hn

include hp hs hc hd hg in
example (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFiberClasses (⟨p,hp.continuous⟩ : C(Y,B)) a 1) (hn : α ≠ 0) :
    2 ≤ finrank ℂ (holomorphicCohomology E Y 1) := by
  have := curveGenus_lt_irregularity_of_invariant hp hs hc hd a α hf hn
  omega

include hp hs hc hd hg hr h in
example (a : ↥(⊤ : Opens B))
    (α : RationalCohomology ↥(p ⁻¹' {a.val}) 1)
    (hf : α ∈ invariantFiberClasses (⟨p,hp.continuous⟩ : C(Y,B)) a 1) (hn : α ≠ 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) :=
  h.model_of_cover_invariant hp hs hc hd hg hr a α hf hn

end

section
open Module TauCeti
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

variable {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [ConnectedSpace Y] {p : Y → X}

example (h : IsSurfaceOfGeneralType E X) (hp : IsCoveringMap p) (hb : 2 < firstBettiNumber Y) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    letI := t2Space_of_coveringMap hp
    letI := liftAtlas E hp.isLocalHomeomorph
    letI := isManifold_liftAtlas (F := E) (𝕜 := ℂ) hp.isLocalHomeomorph
    eulerChar X ≤ 0 → ∃ (M : MinimalModel E Y), IsSurfaceOfGeneralType E M.Space ∧
      2 ≤ finrank ℂ (holomorphicCohomology E M.Space 1) ∧
      (letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) M.Space; eulerChar M.Space ≤ 0) :=
  h.model_of_cover_betti_ne_two hp hb.ne'

end

section

open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  (M : MinimalModel E X) {c : SurfaceClass}

-- The order is taken on the minimal model, even when the source has exceptional curves.
example (h : M.HasClass c) (hk : kodairaDimension E X = 0) :
    canonicalOrder E M.Space = firstPluricanonicalDegree E X := by
  simp [M.canonicalOrder_eq_of_hasClass h, hk]

example (h : M.HasClass c) (hk : kodairaDimension E X ≠ 0) :
    canonicalOrder E M.Space = 0 := by
  simp [M.canonicalOrder_eq_of_hasClass h, hk]

-- A multiple fiber is allowed. Both numbers refer to the original surface.
example (h : IsEllipticSurface E M.Space) (hχ : structureEulerChar E X = 0) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    canonicalSquare X M.finrank = -(M.steps : ℤ) ∧ eulerChar X = (M.steps : ℤ) :=
  M.numbers_of_elliptic_model h hχ

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p)
  (hm : IsMinimalSurface E X) (h : IsSurfaceOfGeneralType E X)

include hp hs hm h in
example (hb : 2 ≤ curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  hm.eulerChar_pos_of_high_base_genus hp hs h hb

include hp hs hm h in
example (hb : 0 < curveGenus B) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 0 → curveGenus B = 1 :=
  fun hz ↦ ((hm.eulerChar_eq_zero_iff_positive_genus_map hp hs h hb).mp hz).1

end

section
open Filter CategoryTheory ComplexGeometry.Singular ANNS.AlgebraicTopology ANNS.Integral.SimplicialCochains
open ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
open scoped Simplicial Topology ComplexConjugate

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example : curveGenus B = finrank ℂ (holomorphicCohomology ℂ B 1) :=
  curveGenus_eq_finrank_holomorphicCohomology B

example : realPeriodImage ℂ B 1 = ⊤ :=
  realPeriodImage_eq_top_curve B

example {g f : B → ℂ} (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
    (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (x : B)
    (hm : ∀ y, ‖g y‖ ^ 2 / 2 - (f y).im ≤ ‖g x‖ ^ 2 / 2 - (f x).im) :
    ∀ᶠ y in 𝓝 x, g y = g x ∧ f y = f x :=
  eventually_eq_of_square_im_max hg hf x hm

example (f : B → ℂ) (l : B → ℝ) (i j k : B) :
    (l i - l j - (f j * conj (f j - f i)).im) +
    (l j - l k - (f k * conj (f k - f j)).im) -
    (l i - l k - (f k * conj (f k - f i)).im) =
      ((f k - f j) * conj (f j - f i)).im :=
  Singular.area_difference_add f l i j k

example (a : SC (G := ℂ) (singularSet B) 1) (w : Cochain (singularSet B) ℝ 1)
    (hw : ∀ s, differential (singularSet B) ℝ 1 w s =
      (a.val ((singularSet B).δ 0 s) * conj (a.val ((singularSet B).δ 2 s))).im)
    (hh : singularToHolomorphic ℂ B (AddMonoidHom.id ℂ) 1
      (ordinaryClass (TopCat.of B) ℂ 1 a) = 0) :
    ordinaryClass (TopCat.of B) ℂ 1 a = 0 :=
  ordinaryClass_zero_of_area a w hw hh

end

section
open Singular RationalCohomology
open scoped ComplexConjugate

variable {I X Y : Type} [Fintype I] [TopologicalSpace X] [TopologicalSpace Y]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]

example (Q : I → I → ℚ) (z : I → ℂ) :
    periodArea Q (fun i ↦ conj (z i)) = -periodArea Q z :=
  periodArea_conj Q z

example (x y : I → ℚ) (z : I → ℂ) :
    periodArea (fun i j ↦ x i * y j) z =
      ((∑ j, (y j : ℂ) * z j) * conj (∑ i, (x i : ℂ) * z i)).im :=
  periodArea_product x y z

example (f : C(X,Y)) (x y : RationalCohomology Y 1) :
    periodCup X (pullback f 1 x) (pullback f 1 y) = pullback f 2 (periodCup Y x y) :=
  periodCup_pullback f x y

example (f : C(X,Y)) (n : ℕ) (x : RationalCohomology Y n) :
    rationalCochainCoordinates X n (pullback f n x) = pullback f n (rationalCochainCoordinates Y n x) :=
  rationalCochainCoordinates_pullback f x

example : finrank ℚ (RationalCohomology B 2) = 1 :=
  finrank_top_rationalCohomology_curve B

example (e : B ≃ₜ X) (Q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
    {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    {z : I → ℂ} (hz : z ≠ 0)
    (h : ∑ i, z i • rationalToHolomorphic ℂ B 1 (pullback e.toContinuousMap 1 (x i)) = 0) :
    periodArea (fun i j ↦ Q (periodCup X (x i) (x j))) z ≠ 0 :=
  periodArea_ne_zero_of_homeomorph e Q hx hz h

end

section
open PeriodKernel RationalCohomology

variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}

example (Q : I → I → ℚ) (r : ℝ) (v : I → ℂ) :
    periodArea Q ((r : ℂ) • v) = r ^ 2 * periodArea Q v :=
  periodArea_real_smul Q r v

example (A : (I → ℂ) →L[ℂ] (J → ℂ)) (v : I → ℂ) :
    conjugate A v = 0 ↔ A (fun i ↦ star (v i)) = 0 :=
  conjugate_kernel A v

example (P : (I → ℂ) →L[ℂ] (J → ℂ))
    (hp : ∀ v, P v = 0 → 0 ≤ periodArea Q v → v = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v, 0 ≤ periodArea Q v → ‖v‖ ≤ c * ‖P v‖ :=
  exists_bound P hp

example {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
    (hn : ∀ t, ∀ v ∈ S t, v ≠ 0 → periodArea Q v ≠ 0) (t s : ℂ) : S t = S s :=
  hS.eq hn t s

variable {X : Type} [TopologicalSpace X]
  {Y : ℂ → Type} [∀ t, TopologicalSpace (Y t)] [∀ t, ChartedSpace ℂ (Y t)]
  [∀ t, IsManifold 𝓘(ℂ) ∞ (Y t)] [∀ t, T2Space (Y t)]
  [∀ t, CompactSpace (Y t)] [∀ t, ConnectedSpace (Y t)]

example
    {S : ℂ → Set (I → ℂ)} (hS : PeriodKernel.HasEquations S)
    (e : ∀ t : ℂ, Y t ≃ₜ X) {x : I → RationalCohomology X 1} (hx : LinearIndependent ℚ x)
    (h : ∀ t, ∀ z ∈ S t, ∑ i, z i • rationalToHolomorphic ℂ (Y t) 1
      (pullback (e t).toContinuousMap 1 (x i)) = 0) (t s : ℂ) : S t = S s :=
  hS.eq_of_marked_curves e hx h t s

end

section
open Function Filter TopologicalSpace RationalCohomology
open scoped Topology

section
variable {X B F Z : Type} [TopologicalSpace X] [TopologicalSpace B]
  [TopologicalSpace F] [TopologicalSpace Z] [LocallyPathConnectedSpace Z]
  {p : C(X,B)} {u : Z → B} (hu : Continuous u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z})) (he : Continuous fun a : Z × F ↦ (e a.1 a.2).val)
  {U : Opens B} {t : Z} (ht : u t ∈ U)

include hu he ht in
example {Y : Type} [TopologicalSpace Y] [ContractibleSpace ↥U]
    (w : FiberProductChart p (U : Set B) Y) (x : RationalCohomology F 1) :
    ∃ α : RationalCohomology ↥(p ⁻¹' (U : Set B)) 1, ∀ᶠ s in 𝓝 t, ∀ hs : u s ∈ U,
      pullback (inclusionInTube p (U := U) ⟨u s,hs⟩) 1 α =
        pullback (e s).symm.toContinuousMap 1 x :=
  exists_marked_tube_class hu e he ht w x
end

example {I J B : Type} [Fintype I] [Fintype J] [TopologicalSpace B] [ChartedSpace ℂ B]
    {U : Opens B} {u : ℂ → B} {t : ℂ} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u) (ht : u t ∈ U)
    (f : I → J → HolomorphicFunction ℂ U) :
    ∃ A : ℂ → (I → ℂ) →L[ℂ] (J → ℂ), DifferentiableAt ℂ A t ∧
      ∀ s (hs : u s ∈ U) (v : I → ℂ), A s v = 0 ↔
        ∀ j, (∑ i, v i * f i j ⟨u s,hs⟩) = 0 :=
  exists_period_equation_matrix hu ht f

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (a : E ≃ₗ[ℂ] ℂ × ℂ)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F I : Type} [TopologicalSpace F] [Fintype I]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)
  (x : Basis I ℚ (RationalCohomology F 1))

include hu he hc

example : PeriodKernel.HasEquations (fun t ↦ fiberPeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x) :=
  hasEquations_fiberPeriodRelations hp hpr a hd hc hu e he x

example (t s : ℂ) (v : I → ℂ) :
    v ∈ fiberPeriodRelations hp hpr a (u t) (fun y _ ↦ hd y) (e t) x ↔
    v ∈ fiberPeriodRelations hp hpr a (u s) (fun y _ ↦ hd y) (e s) x := by
  rw [fiberPeriodRelations_eq hp hpr a hd hc hu e he x t s]

example (w : ℂ) :
    fiberPeriodRelations hp hpr a (u w) (fun y _ ↦ hd y) (e w) x =
    fiberPeriodRelations hp hpr a (u 0) (fun y _ ↦ hd y) (e 0) x :=
  fiberPeriodRelations_eq hp hpr a hd hc hu e he x w 0
end

section
open PeriodKernel RationalCohomology

example (X : Type) [TopologicalSpace X] (n : ℕ)
    [Module.Finite ℤ (IntegralHomology X n)] :
    ∃ (I : Type) (_ : Fintype I) (b : Basis I ℚ (RationalCohomology X n)),
      ∀ f : C(X,X), ∀ i j, ∃ a : ℤ, b.repr (pullback f n (b j)) i = (a : ℚ) :=
  exists_basis_integral_pullback X n

example (X : Type) [TopologicalSpace X] (n : ℕ)
    [Module.Finite ℤ (IntegralHomology X n)] (q : RationalCohomology X n ≃ₗ[ℚ] ℚ)
    (e : X ≃ₜ X) :
    ∃ a : ℚ, (a = 1 ∨ a = -1) ∧ ∀ v, q (pullback e.toContinuousMap n v) = a * q v :=
  exists_sign_of_rank_one q e

example (c : ℝ) :
    {q : ℚ | (∃ a : ℤ, q = (a : ℚ)) ∧ ‖(q : ℂ)‖ ≤ c}.Finite :=
  finite_integral_entries c

section
variable {I V : Type} [Fintype I] [AddCommGroup V] [Module ℚ V]
  (x : Basis I ℚ V)

example (f : V →ₗ[ℚ] V) {W : Type} [AddCommGroup W] [Module ℚ W] [Module ℂ W]
    (P : V →ₗ[ℚ] W) (z : I → ℂ) :
    (∑ i, transform (columns x f) z i • P (x i)) = ∑ i, z i • P (f (x i)) :=
  transform_relation x f P z
end

section
variable {I J : Type} [Fintype I] [Fintype J] {Q : I → I → ℚ}
  {A : (I → ℂ) →L[ℂ] (J → ℂ)}
  (hn : ∀ v, A v = 0 → v ≠ 0 → periodArea Q v ≠ 0)
  (hd : 2 * Fintype.card J ≤ Fintype.card I)

include hn hd

example (z : I → ℂ) : ∃ v w, A v = 0 ∧ A w = 0 ∧ z = v + (fun i ↦ star (w i)) :=
  exists_kernel_conjugate_sum hn hd z

example : {M : I → I → ℚ | (∀ i j, ∃ a : ℤ, M i j = (a : ℚ)) ∧
    (∀ z, A z = 0 → A (transform M z) = 0) ∧
    (∀ z, |periodArea Q (transform M z)| = |periodArea Q z|)}.Finite :=
  finite_integral_stabilizer hn hd
end

variable {X I : Type} [TopologicalSpace X] [Fintype I]
  [Module.Finite ℤ (IntegralHomology X 2)]
  (q : RationalCohomology X 2 ≃ₗ[ℚ] ℚ)
  (x : Basis I ℚ (RationalCohomology X 1))

example (e : X ≃ₜ X) (z : I → ℂ) :
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j)))
      (transform (columns x (pullback e.toContinuousMap 1)) z)| =
    |periodArea (fun i j ↦ q (periodCup X (x i) (x j))) z| :=
  abs_periodArea_pullback q x e z

example {S : ℂ → Set (I → ℂ)} (hS : HasEquations S)
    (hn : ∀ v ∈ S 0, v ≠ 0 → periodArea (fun i j ↦ q (periodCup X (x i) (x j))) v ≠ 0)
    {W : Type} (e : W → (X ≃ₜ X))
    (hint : ∀ w i j, ∃ a : ℤ, x.repr (pullback (e w).toContinuousMap 1 (x j)) i = (a : ℚ))
    (hp : ∀ w z, z ∈ S 0 → transform (columns x (pullback (e w).toContinuousMap 1)) z ∈ S 0) :
    (Set.range fun w ↦ pullback (e w).toContinuousMap 1).Finite :=
  finite_period_pullbacks q x hS 0 hn e hint hp
end

section
open Function RationalCohomology

section
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {a b c : B}
  (e : F ≃ₜ ↥(p ⁻¹' {a})) (d : F ≃ₜ ↥(p ⁻¹' {b})) (h : a = b)

example (x : F) : (d (changeMarking e d h x)).val = (e x).val :=
  changeMarking_apply e d h x

example (g : F ≃ₜ ↥(p ⁻¹' {c})) (h' : b = c) :
    (changeMarking e d h).trans (changeMarking d g h') =
      changeMarking e g (h.trans h') :=
  changeMarking_trans e d h g h'
end

section
variable {X B F : Type} [TopologicalSpace X] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B} (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  [T2Space X] [CompactSpace F]
  (he : Continuous fun z : ℂ × F ↦ (e z.1 z.2).val)

include he

example (n : ℕ) (v w : translationPeriods u) :
    homeomorphPullback (markingReturn e (v+w)) n =
      homeomorphPullback (markingReturn e v) n * homeomorphPullback (markingReturn e w) n :=
  homeomorphPullback_markingReturn_add e he n v w

example (n : ℕ)
    (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap n).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : translationPeriods u,
      pullback (markingReturn e (m • w)).toContinuousMap n = LinearMap.id :=
  exists_nsmul_markingReturn e he n hf

example (hf : (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap 1).Finite) :
    ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g 1 = pullback (e 0).toContinuousMap 1 :=
  exists_multiple_pullback_return e he 1 hf
end

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [PreconnectedSpace X] [T2Space X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
  (d : finrank ℂ E = 2)
  (hd : ∀ x, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  [SecondCountableTopology X] [SecondCountableTopology B] [Nontrivial B]
  {F : Type} [TopologicalSpace F]
  {u : ℂ → B} (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
  (e : ∀ z, F ≃ₜ ↥(p ⁻¹' {u z}))
  (he : Continuous fun v : ℂ × F ↦ (e v.1 v.2).val)

include hp hpr hd hc hu he

example (a : E ≃ₗ[ℂ] ℂ × ℂ) :
    (Set.range fun w ↦ pullback (markingReturn e w).toContinuousMap 1).Finite :=
  finite_range_markingReturn hp hpr a hd hc hu e he

include d in
example : ∃ m : ℕ, 0 < m ∧ ∀ w : ℂ, Periodic u w →
      ∀ g : C(F, ↥(p ⁻¹' {u 0})), (∀ x, (g x).val = (e (m * w) x).val) →
        pullback g 1 = pullback (e 0).toContinuousMap 1 :=
  exists_multiple_regular_fiber_returns hp hpr d hd hc hu e he

include d in
example (w : ℂ) (hw : Periodic u w) :
    ∃ m : ℕ, 0 < m ∧ ∀ g : C(F, ↥(p ⁻¹' {u 0})),
      (∀ x, (g x).val = (e (m * w) x).val) →
      pullback g 1 = pullback (e 0).toContinuousMap 1 := by
  obtain ⟨m,hm,h⟩ := exists_multiple_regular_fiber_returns hp hpr d hd hc hu e he
  exact ⟨m,hm,h w hw⟩
end


section
open SurfaceIndex LineCocycle
open scoped ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]

example {ι : Type} (d : finrank ℂ E = 2) {K : LineCocycle E X ι}
    (ha : algebraicDimension E X = 2) (h : K.IsNefOnCurves d)
    (hp : 0 < K.intersectionNumber d K)
    {s : K.sections} (D : IsCompactDivisor s) (hz : ∃ x, s.val x = 0) :
    (D.powSection 2).IsNumericallyConnected d :=
  connected_power_of_positive ha h hp D hz (by decide)

example {α β : holomorphicOneForms E X} (h : HasLocalPrimitives α)
    (k : HasLocalPrimitives β) (c : ℂ) : HasLocalPrimitives (α + c • β) :=
  h.add (k.smul c)

example {Z : Set X} (a : EmbeddedAtlas ℂ E Z)
    (hk : IsCompact Z) (hc : IsConnected Z) (hg : a.genus = 1) :
    Nontrivial (RationalCohomology Z 1) :=
  a.nontrivial_rationalCohomology_of_genus_pos hk hc (by omega)

example (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  h.eulerChar_pos

example (M : MinimalModel E X) (h : IsSurfaceOfGeneralType E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    (M.steps : ℤ) < eulerChar X :=
  M.steps_lt_eulerChar_of_generalType h

example (h : IsSurfaceOfGeneralType E X) (hm : IsMinimalSurface E X)
    (hq : 2 ≤ finrank ℂ (holomorphicCohomology E X 1)) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    0 < eulerChar X :=
  positive_of_irregularity hm h hq

variable {B F : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [Nontrivial B] [TopologicalSpace F]
  {p : X → B} {u : ℂ → B}

example (T : FiberMotion p u F) (w : ℂ) (hw : u w = u 0) :
    RationalCohomology ↥(p ⁻¹' {u 0}) 1 →ₗ[ℚ] RationalCohomology F 1 :=
  RationalCohomology.pullback (T.atReturn w hw) 1

example (T : FiberMotion p u F) (d : finrank ℂ E = 2)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
    (hd : ∀ x, Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (hu : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ u)
    (hret : ∀ w : ℂ, u w = u 0 → ∀ z, u (z + w) = u z) :
    T.HasFinitePeriods :=
  T.hasFinitePeriods_of_submersion d hp hd hc hu hret

end

section
open TopologicalSpace

example {X B F : Type} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace F]
    [T2Space X] {p : C(X,B)} {u : ℂ → B} (T : FiberMotion p u F)
    (hu : IsCoveringMap u) [CompactSpace ↥(p ⁻¹' {u 0})]
    (hr : ∀ z (h : u z = u 0), RationalCohomology.pullback (T.atReturn z h) 1 =
      RationalCohomology.pullback (T.atReturn 0 rfl) 1)
    (α : RationalCohomology ↥(p ⁻¹' {u 0}) 1) :
    α ∈ invariantFiberClasses p (⟨u 0,trivial⟩ : ↥(⊤ : Opens B)) 1 :=
  T.mem_invariant_of_returns hu hr α

end

section
open PointBlowup
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] (e : E ≃L[ℂ] ℂ × ℂ) (a : X)
  [T2Space X] [IsManifold 𝓘(ℂ,E) ∞ X] [FiniteDimensional ℂ E] [CompactSpace X]
  {ι κ : Type*} (L : LineCocycle E X ι) (P : LineCocycle E X κ)

example :
    (signedTransform e a L (-1)).intersectionNumber (finrank_eq_two e)
      (transformLine e a P 1) = L.intersectionNumber (finrank_eq_two e) P + 1 := by
  rw [← signedTransform_natCast, intersectionNumber_signedTransform]
  simp

example :
    (signedTransform e a L (-1)).holomorphicEulerChar = L.holomorphicEulerChar := by
  have h := holomorphicEulerChar_signedTransform e a L (-1)
  norm_num at h
  omega

example :
    (transformLine e a L 1).holomorphicEulerChar = L.holomorphicEulerChar - 1 := by
  have h := holomorphicEulerChar_signedTransform e a L ((1 : ℕ) : ℤ)
  rw [signedTransform_natCast] at h
  norm_num at h
  omega

example :
    ∃ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 ∧
      ((A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
          A.holomorphicEulerChar + B.holomorphicEulerChar ↔
        (L.tensor P).holomorphicEulerChar - L.holomorphicEulerChar - P.holomorphicEulerChar +
          structureEulerChar E X = L.intersectionNumber (finrank_eq_two e) P) := by
  obtain ⟨A,B,hAB,h⟩ := exists_orthogonal_euler_pair e a L P
  exact ⟨A,B,hAB,by omega⟩

example (hk : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (hl : (L.homLine (canonicalLine E X)).holomorphicEulerChar = L.holomorphicEulerChar)
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    L.riemannRochDifference (finrank_eq_two e) = 0 :=
  sub_eq_zero.mpr (surfaceRiemannRoch_of_orthogonal_pairs e a L hk hl h)

example (hk : (canonicalLine E X).holomorphicEulerChar = structureEulerChar E X)
    (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
      A.intersectionNumber (finrank_eq_two e) B = 0 →
      (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
        A.holomorphicEulerChar + B.holomorphicEulerChar) :
    ((canonicalLine E X).power (-1 : ℤ)).holomorphicEulerChar =
      structureEulerChar E X + canonicalSquare X (finrank_eq_two e) := by
  obtain ⟨A,B,hAB,he⟩ := exists_orthogonal_anticanonical_pair e a hk
  have := h A B hAB
  omega

end

section
open CategoryTheory SheafScalars

variable {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
  (h : LocallyContractibleSpace X) [FiniteCWType X]

include h

example (q : ℕ) : finrank ℂ ((SheafScalars.constant X).H q) = (bettiNumber X q).toNat :=
  finrank_constant h q

example : (SheafScalars.constant X).FiniteCohomology := finiteCohomology_constant h

example : (SheafScalars.constant X).eulerChar = TauCeti.eulerChar X := eulerChar_constant h

end

section
open CategoryTheory SheafScalars
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  (A : SheafOfModules.{0} (holomorphicStructureSheaf E X))

example (q : ℕ) :
    (ofModule A).H q ≃ₗ[ℂ] moduleCohomology A q := moduleEquiv A q

example : (ofModule A).eulerChar = moduleEulerChar A := eulerChar_ofModule A

end

section
open CategoryTheory SheafScalars
variable {I : Type} [Category.{0} I] {J : GrothendieckTopology I}
  [HasSheafify J AddCommGrpCat.{0}]
  [CategoryTheory.HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  {S : ShortComplex (Sheaf J AddCommGrpCat.{0})}
  {a : SheafScalars S.X₁} {b : SheafScalars S.X₂} {c : SheafScalars S.X₃}
  (h : S.ShortExact) (hf : Compatible a b S.f) (hg : Compatible b c S.g)

include h hf hg

example (q : ℕ) : Function.Exact (hg.map q) (connecting h hf hg q) :=
  exact_connecting h hf hg q

example (ha : a.FiniteCohomology) (hb : b.FiniteCohomology) : c.FiniteCohomology :=
  finiteCohomology_quotient h hf hg ha hb

example (ha : a.FiniteCohomology) (hc : c.FiniteCohomology) :
    b.eulerChar = a.eulerChar + c.eulerChar :=
  eulerChar_add h hf hg ha (finiteCohomology_extension h hf hg ha hc) hc

end

section
open HolomorphicDeRham Filter
open scoped Topology
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {x a : X} {α β : X → E →L[ℂ] ℂ} (e : Basis (Fin 2) ℂ E)

example {g : E → ℂ} {z : E} (h : ContDiffAt ℂ ∞ g z) :
    exterior e (fderiv ℂ g) z = 0 := exterior_fderiv e h

example (h : RegularAt α x) (ha : x ∈ (chartAt E a).source) :
    exterior e (inChart α a) (chartAt E a x) = transition E x a x * differential e α x :=
  exterior_inChart e h ha

example (h : RegularAt α x) (z : ℂ) :
    differential e (z • α) x = z • differential e α x := differential_smul e z h

example (h : ∀ᶠ y in 𝓝 x, RegularAt α y) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun y ↦ transition E y x y * differential e α y) x :=
  differential_regular e h (mem_chart_source E x)

example (f : X → ℂ) (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y) :
    differential e (mvfderiv 𝓘(ℂ,E) f) x = 0 := differential_gradient e hf

example (h : ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = 0) :
    ∃ f : X → ℂ, ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f y ∧
      mvfderiv 𝓘(ℂ,E) f y = α y := exists_local_primitive e h

example [FiniteDimensional ℂ E] (s : X → ℂ)
    (h : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fun z ↦ transition E z x z * s z) y) :
    ∃ α : X → E →L[ℂ] ℂ, ∀ᶠ y in 𝓝 x, RegularAt α y ∧ differential e α y = s y :=
  exists_local_top_primitive e h

end

section
open CategoryTheory HolomorphicDeRham Filter TopologicalSpace
open scoped Topology TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {U : Opens X} {x : X}

example (f : HolomorphicFunction E U) : gradient f = 0 ↔ IsLocallyConstant f :=
  gradient_eq_zero_iff f

example : (firstComplex E X).Exact ∧ Mono (inclusion E X) := first_exact E X

variable [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E)

example (s : sections E U) (hs : exteriorSection e s = 0) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ f : HolomorphicFunction E V, gradient f = HolomorphicDeRham.restrict i s :=
  exists_gradient e s hs hx

example (s : (canonicalLine E X).sectionsOn U) (hx : x ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), x ∈ V ∧
      ∃ r : sections E V, exteriorSection e r = (canonicalLine E X).restrictSections i s :=
  exists_exteriorSection e s hx

example : (middleComplex X e).Exact := middle_exact X e

example : Epi (d₁ X e) := epi_d₁ X e

example : SheafScalars.Compatible (SheafScalars.ofModule (cotangent E X))
    (SheafScalars.ofModule (canonicalLine E X).moduleSheaf) (d₁ X e) :=
  compatible_d₁ X e

variable [T2Space X] [CompactSpace X]

example (d : finrank ℂ E = 2) (q : ℕ) :
    FiniteDimensional ℂ (moduleCohomology (cotangent E X) q) :=
  finite_cotangent X d q

example (d : finrank ℂ E = 2) :
    ∀ᶠ q in atTop, Subsingleton (moduleCohomology (cotangent E X) q) :=
  eventually_subsingleton_cotangent X d

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = structureEulerChar E X - moduleEulerChar (cotangent E X) +
      (canonicalLine E X).holomorphicEulerChar :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using HolomorphicDeRham.eulerChar_eq X d

-- In dimension zero the Euler characteristic of the structure sheaf is the number of points.
example {F Y : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    [Subsingleton F] [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℂ, F) ∞ Y]
    [T2Space Y] [CompactSpace Y] [DiscreteTopology Y] [Finite Y] :
    structureEulerChar F Y = Nat.card Y := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ, F)) Y
  rw [← HolomorphicDeRham.eulerChar_eq_structure_of_subsingleton F Y, eulerChar_of_discreteTopology]

end

section
open CategoryTheory HolomorphicDeRham TopologicalSpace
open scoped TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

example : moduleCohomology (cotangent E X) 0 ≃ₗ[ℂ] holomorphicOneForms E X :=
  HolomorphicDeRham.cohomologyZero E X

variable [FiniteDimensional ℂ E] {I : Type} [Fintype I] (e : Basis I ℂ E)
  {a : X} {U : Opens X}

example (h : U ≤ chartOpen E a) :
    (I → HolomorphicFunction E U) ≃ₗ[HolomorphicFunction E U] sections E U :=
  expansionEquiv e h

example [DecidableEq I] (h : U ≤ chartOpen E a) (i j : I) :
    coefficient e h i (HolomorphicDeRham.restrict h (HolomorphicDeRham.frame e a j)) =
      if j = i then 1 else 0 :=
  coefficient_frame e h i j

example : HolomorphicModule.HasLocalFrames (cotangent E X) (finrank ℂ E) :=
  HolomorphicDeRham.hasLocalFrames E X

example : ANNSComparison.HasFrames E X (cotangent E X) (finrank ℂ E) :=
  HolomorphicDeRham.hasLocalFrames E X

example (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    (h : HolomorphicModule.HasLocalFrames N 0) (x : X) :
    finrank ℂ (moduleFiber N x) = 0 :=
  h.finrank_moduleFiber x

example : (cotangent E X).IsLocallyFree := HolomorphicDeRham.isLocallyFree E X

example (x : X) : finrank ℂ (moduleFiber (cotangent E X) x) = finrank ℂ E :=
  HolomorphicDeRham.finrank_moduleFiber E x

example (b : Basis (Fin 2) ℂ E) (x : E) :
    exterior b (fun z ↦ b.coord 0 z • (b.coord 1).toContinuousLinearMap) x = 1 := by
  let A := (b.coord 0).toContinuousLinearMap.smulRight (b.coord 1).toContinuousLinearMap
  change exterior b A x = 1
  rw [exterior, A.hasFDerivAt.fderiv]
  simp [A,Basis.coord_apply]

variable [T2Space X]

example : IsCoherent (cotangent E X) := HolomorphicDeRham.isCoherent E X

variable [CompactSpace X]

example : FiniteDimensional ℂ (holomorphicOneForms E X) :=
  finiteDimensional_holomorphicOneForms E X

example (d : finrank ℂ E = 2) (h : (canonicalLine E X).IsTrivial) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using HolomorphicDeRham.eulerChar_eq_of_isTrivial d h

end

section
open HolomorphicDeRham
open scoped TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]
  {ι : Type*} (L : LineCocycle E X ι)

example : (L.homLine (canonicalLine E X)).holomorphicEulerChar =
    (-1 : ℤ) ^ finrank ℂ E * L.holomorphicEulerChar :=
  L.holomorphicEulerChar_homLine_canonical

example : (canonicalLine E X).holomorphicEulerChar =
    (-1 : ℤ) ^ finrank ℂ E * structureEulerChar E X :=
  canonical_holomorphicEulerChar

example (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    TauCeti.eulerChar X = 2 * structureEulerChar E X - moduleEulerChar (cotangent E X) :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using
      HolomorphicDeRham.eulerChar_eq_two_structure (X := X) d
end

section
open PointBlowup
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [FiniteDimensional ℂ E] [T2Space X] [CompactSpace X]
  (e : E ≃L[ℂ] ℂ × ℂ) (a : X) {ι : Type*} (L : LineCocycle E X ι)

example (h : ∀ A B : LineCocycle E (PointBlowup e a) (PointBlowup e a),
    A.intersectionNumber (finrank_eq_two e) B = 0 →
    (A.tensor B).holomorphicEulerChar + structureEulerChar E (PointBlowup e a) =
      A.holomorphicEulerChar + B.holomorphicEulerChar) :
    2 * (L.holomorphicEulerChar - structureEulerChar E X) =
      L.intersectionNumber (finrank_eq_two e) L -
        (canonicalLine E X).intersectionNumber (finrank_eq_two e) L :=
  surfaceRiemannRoch_of_orthogonal_pairs_serre e a L h
end

section

-- The operator uses both neighboring terms and its quotient uses the actual range.
open ANNS.ChapterIII.FrechetHodge FrechetOperator
variable (C : ComplexData) (u : EvenForms C)

example : operator C u 0 = C.d 0 (u 0) + C.b 1 (u 1) := operator_zero C u

example (h : Regular C) (hf : FiniteCohomology C) :
    (OddForms C ⧸ (operator C).range) ≃ₗ[ℂ] oddHarmonic C :=
  cokernelHarmonic C h hf

set_option backward.isDefEq.respectTransparency false in
example (hd : ∀ q, C.d q = 0) (hb : ∀ q, C.b q = 0) : operator C u = 0 := by
  funext i
  simp [operator, hd, hb]

end

section

open ANNS.ChapterIII.FrechetHodge FrechetOperator
variable (C : ComplexData) (h : Regular C) (hf : FiniteCohomology C) (k : ℕ)
  (he : ∀ i, k ≤ i → Harmonic C (evenDegree i) = ⊥)
  (ho : ∀ i, k ≤ i → Harmonic C (evenDegree i + 1) = ⊥)

example : FiniteDimensional ℂ (operator C).ker := kernelFinite C hf k he

example : FiniteDimensional ℂ (OddForms C ⧸ (operator C).range) :=
  cokernelFinite C h hf k ho

example : (operator C).index = ∑ i : Fin k,
    ((Module.finrank ℂ (Harmonic C (evenDegree i)) : ℤ) -
      (Module.finrank ℂ (Harmonic C (evenDegree i + 1)) : ℤ)) :=
  index_eq C h hf k he ho

end

section
open ANNS.ChapterIII ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne DolbeaultSymbol
open scoped Classical
variable {n r q : ℕ} (ξ : H n →L[ℝ] ℝ) (hξ : ξ ≠ 0) (z : H n)
  (v : Fin r → Alg n)

example (hv : ∀ j, ofType 0 (q + 1) (v j))
    (hc : ∀ j, symbolPlus .anti (dualSide .anti 1 ξ z) (v j) = 0) :
    ∃ w : Fin r → Alg n, (∀ j, ofType 0 q (w j)) ∧
      ∀ j, symbolPlus .anti (dualSide .anti 1 ξ z) (w j) = v j :=
  realLinear_coefficient_exact ξ hξ z v hv hc

example (hv : ∀ j, ofType 0 0 (v j))
    (hc : ∀ j, symbolPlus .anti (dualSide .anti 1 ξ z) (v j) = 0) : v = 0 :=
  real_coefficient_injective_zero ξ.differentiableAt (by simpa using hξ) v hv hc

example (a : H n) (ha : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0) (v : Alg n) :
    (symbolPlus .anti a - symbolMinus .anti a)
      (-((∑ i, ‖a i‖ ^ 2 : ℝ) : ℂ)⁻¹ •
        ((symbolPlus .anti a - symbolMinus .anti a) v)) = v :=
  wedge_sub_contraction_inverse a ha v
example (a : H n) (i : Fin n) (hi : a i ≠ 0) (v : Fin 0 → Alg n)
    (hv : ∀ j, ofType 0 (q + 1) (v j)) :
    (∀ j, symbolPlus .anti a (v j) = 0) ↔
      ∃ w : Fin 0 → Alg n, (∀ j, ofType 0 q (w j)) ∧
        ∀ j, symbolPlus .anti a (w j) = v j :=
  coefficient_kernel_iff a i hi v hv

end

section
open ANNS.ChapterIII ComplexTangent
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open DolbeaultSymbol
open scoped Classical
variable {n r : ℕ} (a : H n) (ha : (∑ i, ‖a i‖ ^ 2 : ℝ) ≠ 0)

example : paritySpace n r 0 ≃ₗ[ℂ] paritySpace n r 1 := parityEquiv a ha

example {v : Fin r → Alg n} (hv : ∀ j, ofType 0 0 (v j)) :
    v ∈ paritySpace n r 0 := mem_paritySpace 0 (by decide) hv
end

section
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge DolbeaultSymbol
open scoped Classical
variable {n q : ℕ} (v : Euclidean n)

example (w : Alg n) : w ∈ LinearMap.range (antiDegree n q) ↔ ofType 0 q w :=
  antiDegree_range

example (x : ExteriorAlgebra ℂ (Euclidean n)) :
    antiExterior n (CliffordAlgebra.contractLeft
      (Q := (0 : QuadraticForm ℂ (Euclidean n))) (innerₛₗ ℂ v) x) =
      symbolMinus .anti ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin n)) v) (antiExterior n x) :=
  antiExterior_contract_inner v x
end

section
open ANNS.ChapterIII.Bidegree DolbeaultSymbol

example : antiExterior 0 1 = (1 : Alg 0) := map_one _

example {n r : ℕ} (b : ZMod 2) (v : Fin r → Alg n) :
    v ∈ paritySpace n r b ↔ ∀ j, v j ∈ cliffordParityImage n b :=
  paritySpace_iff_components b v
end

section
open ANNS.ChapterIII ANNS.ChapterIII.OneOne ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric
open Complex Matrix DolbeaultSymbol
open scoped Matrix ComplexConjugate

example (G B : Mat 1) (e : pull G B = 1) :
    dualSide .anti B (realMatrix G (B *ᵥ (I • OneOne.e (0 : Fin 1)))) 0 0 = I := by
  have h := congrFun (dualSide_metric_normal G B e (I • OneOne.e (0 : Fin 1)) 0) 0
  simpa [OneOne.e] using h
end

section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle.Presentation.Hodge.DisplayProbe DolCoordinates
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {p q : ℕ}
  (a b c : P.Display) (x : X) (ha : x ∈ a.base) (hb : x ∈ b.base) (hc : x ∈ c.base)

example (w : Slot a.dim r p q → ℂ) : eval a x (constantForm a p q w) = w :=
  eval_constant a x ha w

example : (ComplexGeometry.DolCoordinates.transition a b x p q).comp
    (ComplexGeometry.DolCoordinates.transition b c x p q) =
      ComplexGeometry.DolCoordinates.transition a c x p q :=
  ComplexGeometry.DolCoordinates.transition_comp a b c x ha hb hc

example (w : Slot b.dim r p q → ℂ) :
    ContDiffOn ℝ ∞ (fun z : H a.dim ↦ ComplexGeometry.DolCoordinates.transition a b (a.e.symm z) p q w)
      {z : H a.dim | z ∈ a.e.target ∧ a.e.symm z ∈ a.base ∧ a.e.symm z ∈ b.base} :=
  transition_contDiffOn a b w

example (f : Slot a.dim r p q → HolBundle.Presentation.FormTopology.smooth a)
    (i : Slot a.dim r p q) :
    eval a x (formOfCoeffs a p q f) i = (f i).val (a.e x) :=
  eval_formOfCoeffs a x ha f i

end

section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle.Presentation.Hodge.DisplayProbe DolCoordinates
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {p q : ℕ} {ι : Type}
  (d : ι → P.Display) (s : ∀ i, X → Slot (d i).dim r p q → ℂ)
  (hs : ∀ i, ContDiffOn ℝ ∞ (fun z : H (d i).dim ↦ s i ((d i).e.symm z))
    ((d i).domain : Set (H (d i).dim)))
  (compat : ∀ i j x, x ∈ (d i).base → x ∈ (d j).base →
    ComplexGeometry.DolCoordinates.transition (d i) (d j) x p q (s j x) = s i x)
  (cover : ∀ x : X, ∃ i, x ∈ (d i).base)

example : ∃! v : P.Form ⊤ p q, ∀ i x, x ∈ (d i).base → eval (d i) x v = s i x :=
  existsUnique_global d s hs compat cover

end

section
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ComplexGeometry.DolbeaultRealAtlas
open scoped Manifold ContDiff
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 0)

example : letI := charted b; IsManifold 𝓘(ℝ,RealModel 0) ∞ X := smooth b ∞

example (x : X) : letI := charted b; chartAt (RealModel 0) x = coord b x := chartAt_eq b x

example (x y : X) (z : RealModel 0)
    (hz : z ∈ ((coord b x).symm.trans (coord b y)).source) :
    0 < LinearMap.det (fderiv ℝ ((coord b x).symm.trans (coord b y)) z).toLinearMap :=
  positive b x y hz

example : toComplex 1 (ComplexGeometry.DolbeaultRealAtlas.axis 1 (Atlas.Paired.index (0 : Fin 1) 1)) =
    Complex.I • OneOne.e (0 : Fin 1) := toComplex_axis_imag _
end

section
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ComplexTangent
open ComplexGeometry.DolbeaultRealAtlas
open scoped Manifold ContDiff
variable {X : Type} [TopologicalSpace X] {n m r : ℕ} {A : Atlas X} (b : A.Pure n)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (a : P.Display) (f : X → F)

example : (letI := charted b
    ContMDiffOn 𝓘(ℝ,RealModel n) 𝓘(ℝ,F) ∞ f (a.base : Set X)) ↔
    ContDiffOn ℝ ∞ (f ∘ a.e.symm) (a.domain : Set (H a.dim)) :=
  contMDiffOn_iff_display b a f

example (c : OpenPartialHomeomorph X (H m)) (hc : A.Admits ⟨m,c⟩) :
    (letI := charted b
     ContMDiffOn 𝓘(ℝ,RealModel n) 𝓘(ℝ,F) ∞ f (∅ : Set X)) ↔
      ContDiffOn ℝ ∞ (f ∘ c.symm) (c '' (∅ : Set X)) :=
  contMDiffOn_iff_chart b hc isOpen_empty (Set.empty_subset _) f
end

section
open scoped Manifold ContDiff
variable {E H X F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace X] [ChartedSpace H X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G] (U : Set X)
  (T : X → F →L[ℂ] G) (v : X → F)

example (h : ∀ w, ContMDiffOn I 𝓘(ℝ,G) ∞ (fun x ↦ T x w) U)
    (hv : ContMDiffOn I 𝓘(ℝ,F) ∞ v U) :
    ContMDiffOn I 𝓘(ℝ,G) ∞ (fun x ↦ T x (v x)) U :=
  ((contMDiffOn_complexCLM_iff I).mpr h).complexCLM_apply I hv

example (h : ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞ T U)
    (u : F ≃L[ℂ] F) (w : G ≃L[ℂ] G) :
    ContMDiffOn I 𝓘(ℝ,F →L[ℂ] G) ∞ (fun x ↦ (w.toContinuousLinearMap.comp (T x)).comp u.toContinuousLinearMap) U :=
  h.complexCLM_comp_fixed I u.toContinuousLinearMap w.toContinuousLinearMap
example (T₀ : X → (Fin 0 → ℂ) →L[ℂ] G) :
    ContMDiffOn I 𝓘(ℝ,(Fin 0 → ℂ) →L[ℂ] G) ∞ T₀ U ↔
      ∀ w, ContMDiffOn I 𝓘(ℝ,G) ∞ (fun x ↦ T₀ x w) U :=
  contMDiffOn_complexCLM_iff I
end

section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle.Presentation.Hodge.DisplayProbe
open scoped Manifold ContDiff
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)

example (x : X) : x ∈ (DolCoordinates.fixedDisplay b P x).base :=
  DolCoordinates.fixedDisplay_mem b P x

example (x : X) : (DolCoordinates.fixedDisplay b P x).dim = n :=
  DolCoordinates.fixedDisplay_dim b P x

example (a c : P.Display) (p q : ℕ) :
    letI := DolbeaultRealAtlas.charted b
    ContMDiffOn 𝓘(ℝ,DolbeaultRealAtlas.RealModel n)
      𝓘(ℝ,(Slot c.dim r p q → ℂ) →L[ℂ] (Slot a.dim r p q → ℂ)) ∞
      (DolCoordinates.transitionCLM a c p q) ((a.cut c.base).base : Set X) :=
  DolCoordinates.transitionCLM_contMDiffOn b a c p q

end

section

open TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle.Presentation.Hodge.DisplayProbe
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r) (p : ℕ)

example : VectorBundleCore ℂ X (∀ i : Fin 0, Slot n r p ((fun _ : Fin 0 ↦ 0) i) → ℂ) X :=
  DolCoordinates.productCore b P p (fun _ : Fin 0 ↦ 0) (ContinuousLinearEquiv.refl ℂ _)

end


section

open TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle.Presentation.Hodge.DisplayProbe
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  {I : Type} [Fintype I] (p : ℕ) (q : I → ℕ)
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
  (e : F ≃L[ℂ] DolCoordinates.ProductModel (n := n) (r := r) p q)

example (v : ∀ k, P.Form ⊤ p (q k)) (i x : X)
    (hx : x ∈ (DolCoordinates.fixedDisplay b P i).base) :
    ((DolCoordinates.productCore b P p q e).localTriv i
      ⟨x, DolCoordinates.formsSection b P p q e v x⟩).2 =
      e.symm (fun k ↦ DolCoordinates.eval (DolCoordinates.fixedDisplay b P i) x (v k)) :=
  DolCoordinates.formsSection_localTriv b P p q e v i x hx

example (v : ∀ k, P.Form ⊤ p (q k)) :
    (DolCoordinates.formsEquivSmoothSections b P p q e).symm
      (DolCoordinates.formsEquivSmoothSections b P p q e v) = v :=
  (DolCoordinates.formsEquivSmoothSections b P p q e).symm_apply_apply v

end


section

open TopologicalSpace ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.FrechetHodge ComplexGeometry.FrechetOperator
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  (b : A.Pure n) (P : HolBundle.Presentation A V r)
  (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)
  {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] DolCoordinates.ProductModel (n := n) (r := r) p
    (fun i : Fin (n+1) ↦ ComplexGeometry.FrechetOperator.evenDegree i))
  (eo : Fo ≃L[ℂ] DolCoordinates.ProductModel (n := n) (r := r) p
    (fun i : Fin (n+1) ↦ ComplexGeometry.FrechetOperator.evenDegree i + 1))

example : (DolCoordinates.sectionOperator b P g h p ee eo).index =
    (ComplexGeometry.DolFinite.finiteFormOperator g h p).index :=
  DolCoordinates.sectionOperator_finiteForm_index b P g h p ee eo

example : (DolCoordinates.euclideanSectionOperator b P g h p).index =
    (ComplexGeometry.DolFinite.finiteFormOperator g h p).index :=
  DolCoordinates.euclideanSectionOperator_index b P g h p

example (v : ∀ k : Fin (n+1), P.Form ⊤ p (ComplexGeometry.FrechetOperator.evenDegree k)) :
    DolCoordinates.euclideanSectionOperator b P g h p
      (DolCoordinates.formsEquivSmoothSections b P p _
        (DolCoordinates.euclideanModelEquiv (n := n) (r := r) p _) v) =
    DolCoordinates.formsEquivSmoothSections b P p _
      (DolCoordinates.euclideanModelEquiv (n := n) (r := r) p _)
      (ComplexGeometry.DolFinite.finiteFormOperator g h p v) := by
  change DolCoordinates.sectionOperator b P g h p _ _ _ = _
  rw [DolCoordinates.sectionOperator_apply, LinearEquiv.symm_apply_apply]

end

section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.Bidegree
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {U : Opens X} {p q : ℕ}

example {f : X → ℂ} (hf : P.SmoothOn U f) (a : P.Inside U) (v : P.Form U p q) :
    DolFirstOrder.column a (P.dbar U p q (hf.mul v)) =
      scale (hf.read a) (DolFirstOrder.column a (P.dbar U p q v)) +
        ∑ i, scale (derivR i (hf.read a))
          ((antiFirst a.val.domain r).coeff i (DolFirstOrder.column a v)) :=
  DolFirstOrder.dbar_mul_column hf a v

example [T2Space X] [CompactSpace X] {b : A.Pure n}
    (g : Fundamental.Metric b) (h : P.Metric) {f : X → ℂ} (hf : P.SmoothOn ⊤ f)
    (a : P.Inside ⊤) (v : P.Form ⊤ p (q+1)) :
    DolFirstOrder.column a (HolBundle.Presentation.Hodge.dagger g h p q (hf.mul v)) =
      scale (hf.read a) (DolFirstOrder.column a (HolBundle.Presentation.Hodge.dagger g h p q v)) +
        ∑ i, scale (derivR i (hf.read a))
          ((daggerFirst (a.val.baseMetric g) (h.Γ a.val)).coeff i (DolFirstOrder.column a v)) :=
  DolFirstOrder.dagger_mul_column g h hf a v

end


section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.WithFrame
open HolBundle.Presentation.Hodge.DisplayProbe
open HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart
variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}
  (g : Fundamental.Metric b) (h : P.Metric)
  {f : X → ℝ} (hf : P.SmoothOn ⊤ (Complex.ofReal ∘ f))
  (a : P.Inside ⊤) {z : H a.val.dim} (hz : z ∈ a.val.domain)

example (v : P.Form ⊤ 0 1) (B : ANNS.ChapterIII.OneOne.Mat a.val.dim)
    (e : ANNS.ChapterIII.OneOne.pull ((a.val.baseMetric g).m z) B = 1) (l : Fin r) :
    ANNS.ChapterIII.Bidegree.back B (HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.value z
      (DolFirstOrder.column a (P.dbar ⊤ 0 1 (hf.mul v)) +
       DolFirstOrder.column a (HolBundle.Presentation.Hodge.dagger g h 0 0 (hf.mul v)) -
       (hf.read a).val z •
        (DolFirstOrder.column a (P.dbar ⊤ 0 1 v) +
         DolFirstOrder.column a (HolBundle.Presentation.Hodge.dagger g h 0 0 v))) l) =
      (ANNS.ChapterIII.Bidegree.FiberHodge.symbolPlus .anti (ANNS.ChapterIII.Bidegree.FiberHodge.dualSide .anti B (f ∘ a.val.e.symm) z) -
       ANNS.ChapterIII.Bidegree.FiberHodge.symbolMinus .anti (ANNS.ChapterIII.Bidegree.FiberHodge.dualSide .anti B (f ∘ a.val.e.symm) z))
        (ANNS.ChapterIII.Bidegree.back B (HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.value z (DolFirstOrder.column a v) l)) :=
  DolFirstOrder.normal_form_commutator g h hf a v hz B e l

example (v : P.Form ⊤ 0 0) (B : ANNS.ChapterIII.OneOne.Mat a.val.dim) (l : Fin r) :
    ANNS.ChapterIII.Bidegree.back B (HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.value z (DolFirstOrder.column a (P.dbar ⊤ 0 0 (hf.mul v)) -
      (hf.read a).val z • DolFirstOrder.column a (P.dbar ⊤ 0 0 v)) l) =
      ANNS.ChapterIII.Bidegree.FiberHodge.symbolPlus .anti
        (ANNS.ChapterIII.Bidegree.FiberHodge.dualSide .anti B (f ∘ a.val.e.symm) z)
          (ANNS.ChapterIII.Bidegree.back B (HolBundle.Presentation.Hodge.DisplayProbe.LaplaceChart.value z (DolFirstOrder.column a v) l)) :=
  DolFirstOrder.normal_form_commutator_zero hf a hz v B l

end

section

open CategoryTheory TopologicalSpace ANNS.ChapterIII.ComplexGeometry
open ANNS.ChapterIII.ComplexTangent
open scoped ContDiff Manifold

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}
  (g : Fundamental.Metric b) (h : P.Metric) (p : ℕ)
  {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] DolCoordinates.ProductModel (n := n) (r := r) p
    (fun i : Fin (n+1) ↦ ComplexGeometry.FrechetOperator.evenDegree i))
  (eo : Fo ≃L[ℂ] DolCoordinates.ProductModel (n := n) (r := r) p
    (fun i : Fin (n+1) ↦ ComplexGeometry.FrechetOperator.evenDegree i + 1))
  {φ : X → ℂ}
  (hφ : letI := DolbeaultRealAtlas.charted b
    ContMDiff 𝓘(ℝ,DolbeaultRealAtlas.RealModel n) 𝓘(ℝ,ℂ) ∞ φ)
  (c : OpenPartialHomeomorph X (DolbeaultRealAtlas.RealModel n))
  (hc : letI := DolbeaultRealAtlas.charted b
    c ∈ atlas (DolbeaultRealAtlas.RealModel n) X)
  (x : X) (hx : x ∈ c.source) (hv : φ x = 0)
  (hd : fderiv ℝ (φ ∘ c.symm) (c x) = 0)
  (s t : DolCoordinates.smoothSections b P p
    (fun i : Fin (n+1) ↦ ComplexGeometry.FrechetOperator.evenDegree i) ee)

example (ht : ∀ y, t.val y = φ y • s.val y) :
    (DolCoordinates.sectionOperator b P g h p ee eo t).val x = 0 :=
  DolFirstJet.sectionOperator_zero_jet_of_values (b := b) P g h p ee eo hφ c hc x hx hv hd s t ht

example :
    (DolFirstJet.scalarSection (b := b) P p ee (DolFirstJet.scalar_smoothOn b P hφ) s).val x =
      φ x • s.val x :=
  DolFirstJet.scalarSection_apply (b := b) P p ee (DolFirstJet.scalar_smoothOn b P hφ) s x

example (hn : n = 0) (hr : r = 0) (ht : ∀ y, t.val y = φ y • s.val y) :
    (DolCoordinates.sectionOperator b P g h p ee eo t).val x = 0 := by
  subst n
  subst r
  exact DolFirstJet.sectionOperator_zero_jet_of_values (b := b) P g h p ee eo hφ c hc x hx hv hd s t ht

end


section

open ANNS.ChapterIII.Bidegree
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Hodge.DisplayProbe

example {n r : ℕ} (u : DolParityCoordinates.Model n r 0) :
    (DolParityCoordinates.parityCoordinates (b := 0) (by decide) u).val =
      ∑ i : Fin (n+1), vector (u i) :=
  DolParityCoordinates.parityCoordinates_apply (by decide) u

example {n r : ℕ} (u : DolParityCoordinates.Model n r 1) :
    (DolParityCoordinates.parityCoordinates (b := 1) (by decide)).symm
      (DolParityCoordinates.parityCoordinates (b := 1) (by decide) u) = u :=
  (DolParityCoordinates.parityCoordinates (b := 1) (by decide)).symm_apply_apply u

example (u : DolParityCoordinates.Model 0 0 1) :
    (DolParityCoordinates.parityCoordinates (b := 1) (by decide)).symm
      (DolParityCoordinates.parityCoordinates (b := 1) (by decide) u) = u :=
  (DolParityCoordinates.parityCoordinates (b := 1) (by decide)).symm_apply_apply u

example {n r : ℕ} (G B : ANNS.ChapterIII.OneOne.Mat n)
    (e : ANNS.ChapterIII.OneOne.pull G B = 1)
    (v : DolbeaultSymbol.parityNat n r 0) :
    DolParityCoordinates.normalParityCoordinates (b := 0) (by decide) G B e
      ((DolParityCoordinates.normalParityCoordinates (b := 0) (by decide) G B e).symm v) = v :=
  (DolParityCoordinates.normalParityCoordinates (b := 0) (by decide) G B e).apply_symm_apply v

end

section ParitySectionSymbolTests

open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.OneOne
open ANNS.ChapterIII.Bidegree.WithFrame.Connection
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {n r : ℕ} {A : Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} {b : A.Pure n}
  (g : Fundamental.Metric b) (h : P.Metric)
  {f : X → ℝ} (hf : P.SmoothOn ⊤ (Complex.ofReal ∘ f))
  {Fe Fo : Type} [NormedAddCommGroup Fe] [NormedSpace ℂ Fe]
  [NormedAddCommGroup Fo] [NormedSpace ℂ Fo]
  (ee : Fe ≃L[ℂ] Model n r 0) (eo : Fo ≃L[ℂ] Model n r 1)
  (s : smoothSections b P 0 (degree 0) ee) (x : X) (B : Mat n)
  (e : pull (((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x)) B = 1)

example (hzero : f x = 0) :
    let G := ((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x)
    let ξ := ANNS.ChapterIII.Bidegree.FiberHodge.dualSide .anti B (f ∘ (fixedDisplay b P x).e.symm) ((fixedDisplay b P x).e x)
    (normalParityCoordinates (by decide : 1 < 2) G B e
      (eo ((sectionOperator b P g h 0 ee eo
        (DolFirstJet.scalarSection (b := b) P 0 ee hf s)).val x))).val =
    DolbeaultSymbol.parityOperator ξ
      (normalParityCoordinates (by decide : 0 < 2) G B e (ee (s.val x))).val := by
  simpa only [hzero, Complex.ofReal_zero, zero_smul, sub_zero] using
    DolParitySymbol.section_operator_normal_commutator g h hf ee eo s x B e

example (hone : f x = 1) :
    let G := ((fixedDisplay b P x).baseMetric g).m ((fixedDisplay b P x).e x)
    let ξ := ANNS.ChapterIII.Bidegree.FiberHodge.dualSide .anti B (f ∘ (fixedDisplay b P x).e.symm) ((fixedDisplay b P x).e x)
    (normalParityCoordinates (by decide : 1 < 2) G B e
      (eo ((sectionOperator b P g h 0 ee eo
        (DolFirstJet.scalarSection (b := b) P 0 ee hf s)).val x))).val -
      (normalParityCoordinates (by decide : 1 < 2) G B e
        (eo ((sectionOperator b P g h 0 ee eo s).val x))).val =
    DolbeaultSymbol.parityOperator ξ
      (normalParityCoordinates (by decide : 0 < 2) G B e (ee (s.val x))).val := by
  simpa only [hone, Complex.ofReal_one, one_smul] using
    DolParitySymbol.section_operator_normal_commutator g h hf ee eo s x B e

example (hne : fderiv ℝ (f ∘ (fixedDisplay b P x).e.symm)
    ((fixedDisplay b P x).e x) ≠ 0) (hzero : f x = 0) :
    ∃ T : Fe ≃ₗ[ℂ] Fo, ∀ t : smoothSections b P 0 (degree 0) ee,
      (sectionOperator b P g h 0 ee eo
        (DolFirstJet.scalarSection (b := b) P 0 ee hf t)).val x = T (t.val x) := by
  obtain ⟨T, hT⟩ := DolParitySymbol.exists_section_commutator_equiv g h hf ee eo x hne
  refine ⟨T, ?_⟩
  intro t
  simpa only [hzero, Complex.ofReal_zero, zero_smul, sub_zero] using hT t

end ParitySectionSymbolTests

section ColumnTransitionTests

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open scoped Classical

example {n m k r s t : ℕ} (C : Matrix (Fin s) (Fin r) ℂ)
    (D : Matrix (Fin t) (Fin s) ℂ) (J : Matrix (Fin n) (Fin m) ℂ)
    (K : Matrix (Fin m) (Fin k) ℂ) (v : Fin r → Alg n) :
    DolParityTransition.columnPull D K (DolParityTransition.columnPull C J v) =
      DolParityTransition.columnPull (D * C) (J * K) v :=
  DolParityTransition.columnPull_comp C D J K v

example (v : Fin 0 → Alg 0) :
    DolParityTransition.columnPull (1 : Matrix (Fin 0) (Fin 0) ℂ) (1 : Mat 0) v = v :=
  DolParityTransition.columnPull_one v

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)

example {δ : ℕ} (hδ : δ < 2) (i j x : X)
    (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)
    (w : Model n r δ) :
    parityCoordinates hδ (productTransition b P 0 (degree δ) i j x w) =
      DolParityTransition.fixedDisplayParityEquiv b i j x hi hj δ (parityCoordinates hδ w) :=
  DolParityTransition.parityCoordinates_transition_equiv b hδ i j x hi hj w

end ColumnTransitionTests

section MetricTransitionTests

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open ANNS.ChapterIII.ComplexGeometry.HolBundle
open ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation
open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.FiberHodge
open ANNS.ChapterIII.OneOne
open ComplexGeometry.DolCoordinates ComplexGeometry.DolParityCoordinates
open ComplexGeometry.DolParityTransition Complex
open scoped Classical ComplexConjugate Matrix ComplexOrder

-- A nonunitary tangent change requires the pulled-back metric.
example {r s : ℕ} (C : Matrix (Fin s) (Fin r) ℂ) (α β : H 1) (v : Fin r → Alg 1) :
    let J : Mat 1 := (2 : ℂ) • 1
    columnPull C J (fun j ↦ metricSymbol 1 α β (v j)) =
      fun i ↦ metricSymbol (pull 1 J) (α ᵥ* J) (conj ((conj β) ᵥ* J)) (columnPull C J v i) := by
  dsimp only
  apply columnPull_metricSymbol
  · exact Matrix.PosDef.one
  · norm_num [Matrix.det_smul]


-- Dimension zero and coefficient rank zero remain admissible.
example (α β : H 0) (v : Fin 0 → Alg 0) :
    columnPull (1 : Mat 0) (1 : Mat 0) (fun j ↦ metricSymbol 1 α β (v j)) =
      fun i ↦ metricSymbol (pull (1 : Mat 0) 1) (α ᵥ* (1 : Mat 0))
        (conj ((conj β) ᵥ* (1 : Mat 0))) (columnPull (1 : Mat 0) 1 v i) := by
  exact columnPull_metricSymbol 1 1 1 Matrix.PosDef.one (by simp) α β v

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {A : Atlas X}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (H r) V)]
  {P : HolBundle.Presentation A V r} (b : A.Pure n)
  (g : Fundamental.Metric b) (i j x : X)
  (hi : x ∈ (fixedDisplay b P i).base) (hj : x ∈ (fixedDisplay b P j).base)

example (δ : ℕ) (w : Model n r δ) :
    (fixedParityTransitionEquiv b δ i j x hi hj).symm
      (fixedParityTransitionEquiv b δ i j x hi hj w) = w :=
  (fixedParityTransitionEquiv b δ i j x hi hj).symm_apply_apply w

example (ξ : H n →L[ℝ] ℝ) (v : Fin r → Alg n) :
    let a := fixedDisplay b P i
    let d := fixedDisplay b P j
    displayColumnPull a d x (fun k ↦ metricSymbol ((d.baseMetric g).m (d.e x))
      (dualSide .hol 1 ξ (d.e x)) (dualSide .anti 1 ξ (d.e x)) (v k)) =
      fun k ↦ metricSymbol ((a.baseMetric g).m (a.e x))
        (dualSide .hol 1 (ξ ∘ a.coords d) (a.e x))
        (dualSide .anti 1 (ξ ∘ a.coords d) (a.e x)) (displayColumnPull a d x v k) :=
  fixedDisplay_realCovectorSymbol_change b g i j x hi hj ξ v

end MetricTransitionTests

section EllipticFiberIntersectionTests

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)
  (hm : IsRelativelyMinimal E p)

example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hcover : ∀ t, t = i ∨ t = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    D.componentMatrix f.dimension i j = 2 :=
  f.two_components_intersection_eq_two b hm i j hij hcover

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ t, t = i ∨ t = j ∨ t = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (∀ t, D.weight t = D.multiplicity) ∧
      D.componentMatrix f.dimension i j = 1 ∧
      D.componentMatrix f.dimension i k = 1 ∧
      D.componentMatrix f.dimension j k = 1 :=
  f.three_components_form_triangle b hm i j k hij hik hjk hcover

-- The actual fiber bound and the general local classification compose directly.
example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hcover : ∀ t, t = i ∨ t = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    (∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 2) ∨
    (∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection y = 1) := by
  dsimp only
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have htwo := f.two_components_intersection_eq_two b hm i j hij hcover
  rcases D.component_intersection_two f.dimension i j hij htwo with
    ⟨x,hset,hx,_⟩ | ⟨x,y,hxy,hset,hx,hy,_,_⟩
  · exact .inl ⟨x,hset,hx⟩
  · exact .inr ⟨x,y,hxy,hset,hx,hy⟩

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ t, t = i ∨ t = j ∨ t = k) :
    ∃ x y z, i.val ∩ j.val = {x} ∧ i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      ((x = y ∧ y = z) ∨ (x ≠ y ∧ x ≠ z ∧ y ≠ z)) := by
  let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
  have htriangle := f.three_components_form_triangle b hm i j k hij hik hjk hcover
  obtain ⟨x,y,z,hx,hy,hz,hcase,_,_,_⟩ :=
    D.component_triangle_points f.dimension i j k hij hik hjk htriangle.2.1 htriangle.2.2.1 htriangle.2.2.2
  exact ⟨x,y,z,hx,hy,hz,hcase⟩

end EllipticFiberIntersectionTests

section EllipticFiberNodeTests

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)
  (hm : IsRelativelyMinimal E p)

example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j) :
    IsSmoothHypersurface ℂ E i.val :=
  f.component_smooth_of_reducible b hm i j hij

example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hcover : ∀ t, t = i ∨ t = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    (∃ x, localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 2) ∨
    (∃ x y, x ≠ y ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y) := by
  dsimp only
  rcases f.two_components_local_alternatives b hm i j hij hcover with
    ⟨x,_,hx,_⟩ | ⟨x,y,hxy,_,hx,hy⟩
  · exact .inl ⟨x,hx⟩
  · exact .inr ⟨x,y,hxy,hx,hy⟩

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ t, t = i ∨ t = j ∨ t = k) :
    ∃ x y z, (x = y ∧ y = z) ∨
      (x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
        IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z) := by
  obtain ⟨x,y,z,_,_,_,hcase⟩ := f.three_components_local_alternatives b hm i j k hij hik hjk hcover
  rcases hcase with ⟨hxy,hyz,_,_,_⟩ | hnodes
  · exact ⟨x,y,z,.inl ⟨hxy,hyz⟩⟩
  · exact ⟨x,y,z,.inr hnodes⟩

end EllipticFiberNodeTests

section EllipticFiberNormalFormTests

open Function Filter LineCocycle
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)
  (hm : IsRelativelyMinimal E p)

example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) (x : X) (hpoint : i.val ∩ j.val = {x}) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔ (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2 :=
  f.two_components_tangent_normal_form b hm i j hij hcover x hpoint

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) (x : X)
    (hxi : x ∈ i.val) (hxj : x ∈ j.val) (hxk : x ∈ k.val) :
    ∃ q : X → ℂ × ℂ, IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧ q x = 0 ∧
      ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔
        (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1 :=
  f.triple_components_normal_form b hm i j k hij hik hjk hcover x hxi hxj hxk

-- No local coordinate or intersection-pattern hypothesis is needed for the alternatives.
example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    (∃ (x : X) (q : X → ℂ × ℂ), IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧
      q x = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔ (q y).2 = 0 ∨ (q y).2 = (q y).1 ^ 2) ∨
    (∃ x y, x ≠ y ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y) := by
  rcases f.two_components_normal_form_or_nodes b hm i j hij hcover with
    ⟨x,q,_,hq,hq0,hform⟩ | ⟨x,y,hxy,_,hx,hy⟩
  · exact .inl ⟨x,q,hq,hq0,hform⟩
  · exact .inr ⟨x,y,hxy,hx,hy⟩

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    (∃ (x : X) (q : X → ℂ × ℂ), IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ q x ∧
      q x = 0 ∧ ∀ᶠ y in 𝓝 x, y ∈ p ⁻¹' {b} ↔
        (q y).1 = 0 ∨ (q y).2 = 0 ∨ (q y).2 = (q y).1) ∨
    (∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z) := by
  rcases f.three_components_normal_form_or_nodes b hm i j k hij hik hjk hcover with
    ⟨x,q,_,_,_,hq,hq0,hform⟩ | ⟨x,y,z,hxy,hxz,hyz,_,_,_,hx,hy,hz⟩
  · exact .inl ⟨x,q,hq,hq0,hform⟩
  · exact .inr ⟨x,y,z,hxy,hxz,hyz,hx,hy,hz⟩

end EllipticFiberNormalFormTests

section EllipticFiberGraphTests

open Function Filter LineCocycle
open scoped Topology Classical

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [CompactSpace X] [PreconnectedSpace X] [T2Space X]
  {p : X → B} (f : IsEllipticFibration E p) (b : B)
  (hm : IsRelativelyMinimal E p)

example :
    (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Connected :=
  f.component_graph_connected b

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    2 * D.primitiveWeight i =
      ∑ j, if (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j
        then D.primitiveWeight j else 0 :=
  f.primitive_weight_balanced b hm hcard i

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).degree i ≤ 4 :=
  f.component_graph_degree_le_four b hm hcard i

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 4 → ∀ j, G.Adj i j → ∀ k, G.Adj j k → k = i := by
  intro D _ G hdeg j hj k hk
  exact ((f.component_graph_degree_four b hm hcard i hdeg).2 j hj).2 k hk

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) → ∀ i, D.weight i = D.multiplicity :=
  f.component_graph_cycle_weights b hm hcard

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 4 → D.weight i = 2 * D.multiplicity ∧
      ∀ j, G.Adj i j → D.weight j = D.multiplicity :=
  f.component_graph_degree_four_weights b hm hcard i

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) → ∃ (i : _) (p : G.Walk i i), p.IsCycle ∧ ∀ j, j ∈ p.support := by
  intro D _ G hdeg
  exact (f.component_graph_cycle b hm hcard hdeg).1

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    3 ≤ G.degree i → ∃ j k, j ≠ k ∧ G.Adj i j ∧ G.Adj i k ∧
      D.primitiveWeight j < D.primitiveWeight i ∧ D.primitiveWeight k < D.primitiveWeight i :=
  f.component_graph_exists_two_lower b hm hcard i

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    3 ≤ G.degree i → ∃ (a c z₁ z₂ : _) (p : G.Walk a z₁) (q : G.Walk c z₂),
      G.Adj i a ∧ G.Adj i c ∧ z₁ ≠ z₂ ∧ p.IsPath ∧ q.IsPath ∧
      p.support.Disjoint q.support ∧ G.degree z₁ = 1 ∧ G.degree z₂ = 1 := by
  intro D _ G hdeg
  obtain ⟨a,c,z₁,z₂,p,q,ha,hc,_,hne,hp,hq,_,_,hd,_,_,_,_,hz₁,hz₂⟩ :=
    f.component_graph_two_descending_arms b hm hcard i hdeg
  exact ⟨a,c,z₁,z₂,p,q,ha,hc,hne,hp,hq,hd,hz₁,hz₂⟩

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 3 → (∀ j, G.Adj i j → D.primitiveWeight j < D.primitiveWeight i) →
      ∃ A B C : IntersectionMatrix.DescendingArm G D.primitiveWeight i,
        (∀ t, t = i ∨ t ∈ A.path.support ∨ t ∈ B.path.support ∨ t ∈ C.path.support) ∧
        (∀ x ∈ A.path.support, ∀ y ∈ B.path.support, ¬G.Adj x y) := by
  intro D _ G hdeg hstrict
  obtain ⟨A,B,C,_,_,_,_,_,_,hcover,hsep,_,_⟩ :=
    f.component_graph_three_strict_arms b hm hcard i hdeg hstrict
  exact ⟨A,B,C,hcover,hsep⟩

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    G.degree i = 3 → (∀ j, G.Adj i j → D.primitiveWeight j < D.primitiveWeight i) →
    (∀ j, D.primitiveWeight j ≤ D.primitiveWeight i) ∧
    ((Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 9 ∧
      D.primitiveWeight i = 6) ∨
     (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 8 ∧
      D.primitiveWeight i = 4) ∨
     (Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) = 7 ∧
      D.primitiveWeight i = 3)) :=
  f.component_graph_three_arm_numerical_cases b hm hcard i

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    3 ≤ G.degree i → (∃ j, G.Adj i j ∧ D.primitiveWeight j = D.primitiveWeight i) →
      D.primitiveWeight i = 2 := by
  intro D _ G hdeg hequal
  exact (f.component_graph_equal_branch_shape b hm hcard i hdeg hequal).1

example (hcard : 3 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    (∀ i, G.degree i ≤ 2) →
      ∃ (i : _) (q : G.Walk i i), q.IsCycle ∧ (∀ j, j ∈ q.support) ∧
        ∀ j k, G.Adj j k ↔ q.toSubgraph.Adj j k :=
  f.component_graph_cycle_edges b hm hcard

example (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hadj : (curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}).Adj i j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    ∃ x, i.val ∩ j.val = {x} ∧
      localIntersection (D.component i).reducedSection (D.component j).reducedSection x = 1 ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  intro D
  obtain ⟨x,hx,hl,_,hn⟩ := f.component_graph_edge_node b hm hcard i j hadj
  exact ⟨x,hx,hl,hn⟩

example (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∀ i, D.primitiveWeight i ≤ 6 := by
  intro D _ i
  rcases f.component_graph_primitive_cases b hm hcard with h | ⟨_,_,h,_⟩ |
      ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩ | ⟨_,_,_,h⟩
  · rw [h i]; decide
  · have := h i; omega
  · have := h i; omega
  · have := h i; omega
  · exact h i

example (hcard : 4 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    let G := curveIntersectionGraph E {x | (fiberDivisorSection f.holomorphic b).val x = 0}
    ∃! kind : IntersectionMatrix.LargeGraphKind,
      IntersectionMatrix.LargeGraphShape G D.primitiveWeight kind := by
  intro D _ G
  obtain ⟨kind,⟨hs,_,_,_,_⟩,_⟩ := f.component_graph_large_classification b hm hcard
  exact ⟨kind,hs,fun other ho ↦ IntersectionMatrix.LargeGraphShape.unique G D.primitiveWeight ho hs⟩

example (hcard : 2 ≤ Nat.card ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (x : X) (hx : x ∈ p ⁻¹' {b})
    (hu : ∀ i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)),
      x ∈ i.val → x ∈ j.val → i = j) :
    x ∈ hypersurfaceRegularLocus E (p ⁻¹' {b}) :=
  f.component_graph_regular_of_unique_component b hm hcard x hx hu

example : IntersectionMatrix.LargeGraphKind.toKodairaFiberType (.cycle 4) =
    ComplexGeometry.KodairaFiberType.I 4 := rfl

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    (D.component i).arithmeticGenus = 1 :=
  f.sole_component_arithmetic_genus_one b i

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    i.val = p ⁻¹' {b} := f.sole_component_eq_fiber b i

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν)
    (hs : ¬IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    curveGenus Y = 0 ∧ ∃ x,
      x ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) ∧ hν.delta x = 1 ∧
      (∀ y, y ∈ (p ⁻¹' {b}) \ hypersurfaceRegularLocus E (p ⁻¹' {b}) → y = x) ∧
      (Nat.card ↥(ν ⁻¹' {x}) = 1 ∨ Nat.card ↥(ν ⁻¹' {x}) = 2 ∧
        IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x) := by
  rcases f.sole_component_normalization_alternatives b i hν with ⟨h,_⟩ | ⟨hg,x,⟨hx,hd,hu,hc⟩,_⟩
  · exact (hs h).elim
  · exact ⟨hg,x,hx,hd,hu,hc⟩

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X), IsCurveNormalization E (p ⁻¹' {b}) ν := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,_⟩ := f.exists_sole_component_normalization b
  exact ⟨Y,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,ν,hν⟩

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν)
    (hs : ¬IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    ∃ x, (Nat.card ↥(ν ⁻¹' {x}) = 1 ∧ IsOrdinaryCuspAt E (p ⁻¹' {b}) x) ∨
      (Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x) := by
  rcases f.sole_component_normalization_local_models b i hν with ⟨h,_⟩ | ⟨_,x,⟨_,_,_,hc⟩,_⟩
  · exact (hs h).elim
  · exact ⟨x,hc⟩

example (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) (hij : i ≠ j)
    (hcover : ∀ a, a = i ∨ a = j) :
    ∃ x y, x ≠ y ∧ i.val ∩ j.val = {x,y} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y :=
  f.multiple_two_components_nodes b hm hmult i j hij hcover

example (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    ∃ x y z, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ i.val ∩ j.val = {x} ∧
      i.val ∩ k.val = {y} ∧ j.val ∩ k.val = {z} ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) y ∧
      IsOrdinaryDoublePointAt E (p ⁻¹' {b}) z :=
  f.multiple_three_components_nodes b hm hmult i j k hij hik hjk hcover

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))]
    (hmult : let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
      let := D.finite.fintype
      1 < D.multiplicity)
    (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) ∞ Y]
    [T2Space Y] [ConnectedSpace Y] {ν : Y → X}
    (hν : IsCurveNormalization E (p ⁻¹' {b}) ν)
    (hs : ¬IsSmoothHypersurface ℂ E (p ⁻¹' {b})) :
    ∃ x, Nat.card ↥(ν ⁻¹' {x}) = 2 ∧ IsOrdinaryDoublePointAt E (p ⁻¹' {b}) x := by
  obtain ⟨_,x,⟨_,_,_,hc,hn⟩,_⟩ := f.sole_component_multiple_singular_node b hm hmult i hν hs
  exact ⟨x,hc,hn⟩

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    ∃ ty : KodairaFiberType, IrreducibleFiberShape E (p ⁻¹' {b}) ty ∧
      (ty = .I 0 ∨ ty = .I 1 ∨ ty = .II) := by
  obtain ⟨ty,hty,_⟩ := f.sole_component_unique_type b
  refine ⟨ty,hty,?_⟩
  cases hty with
  | smooth => exact .inl rfl
  | node => exact .inr (.inl rfl)
  | cusp => exact .inr (.inr rfl)

example [Subsingleton ↥(divisorComponents (fiberDivisorSection f.holomorphic b))] :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    0 < D.multiplicity ∧ ∃ ty, IrreducibleFiberShape E (p ⁻¹' {b}) ty := by
  obtain ⟨hw,ty,hty,_⟩ := f.sole_component_unique_type_and_weights b
  exact ⟨hw.1,ty,hty⟩

example (i j : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hcover : ∀ a, a = i ∨ a = j) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃ ty, SmallReducibleFiberShape E (p ⁻¹' {b})
        ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) (fun a ↦ a.val) ty ∧
      (ty = .I 2 ∨ ty = .III) ∧ D.componentMatrix f.dimension i j = 2 ∧
      ∀ a, D.weight a = D.multiplicity := by
  obtain ⟨ty,⟨hty,_,hw,_,hij'⟩,_⟩ := f.two_components_unique_type b hm i j hij hcover
  have hc := f.two_components_card b i j hij hcover
  refine ⟨ty,hty,?_,hij',fun a ↦ (hw a).2⟩
  cases hty <;> first | exact .inl rfl | exact .inr rfl | omega

example (i j k : ↥(divisorComponents (fiberDivisorSection f.holomorphic b)))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hcover : ∀ a, a = i ∨ a = j ∨ a = k) :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃ ty, SmallReducibleFiberShape E (p ⁻¹' {b})
        ↥(divisorComponents (fiberDivisorSection f.holomorphic b)) (fun a ↦ a.val) ty ∧
      (ty = .I 3 ∨ ty = .IV) ∧ D.componentMatrix f.dimension i j = 1 ∧
      D.componentMatrix f.dimension i k = 1 ∧ D.componentMatrix f.dimension j k = 1 := by
  obtain ⟨ty,⟨hty,_,_,_,hmat⟩,_⟩ := f.three_components_unique_type b hm i j k hij hik hjk hcover
  have hc := f.three_components_card b i j k hij hik hjk hcover
  refine ⟨ty,hty,?_,hmat⟩
  cases hty <;> first | exact .inl rfl | exact .inr rfl | omega

example : ∃ ty : KodairaFiberType, ∃ m : ℕ,
    0 < m ∧ f.FiberGeometry b ty ∧
      (∀ other, f.FiberGeometry b other → other = ty) ∧
      (1 < m → ∃ n, ty = .I n) := by
  obtain ⟨data,h,hunique⟩ := f.kodaira_fiber_classification b hm
  refine ⟨data.1,data.2,h.2.1,h.2.2.1,?_,h.2.2.2.2.2⟩
  intro other ho
  have he : (other,data.2) = data := hunique (other,data.2)
    ⟨h.1,h.2.1,ho,h.2.2.2.1,h.2.2.2.2.1,
      fun hmult ↦ f.fiberGeometry_multiple b hm (by rw [← h.1]; exact hmult) ho⟩
  exact congrArg Prod.fst he

example :
    let D := isCompactDivisor_of_connected_fibers f.holomorphic b f.proper f.connected
    let := D.finite.fintype
    ∃ m, m = D.multiplicity ∧ 0 < m ∧ ∀ i, D.weight i = m * D.primitiveWeight i := by
  obtain ⟨data,h,_⟩ := f.kodaira_fiber_classification b hm
  exact ⟨data.2,h.1,h.2.1,h.2.2.2.1⟩

example (hmult : 1 < f.fiberMultiplicity b) : ∃ n, f.FiberGeometry b (.I n) := by
  obtain ⟨ty, hty⟩ := f.fiberGeometry_exists b hm
  obtain ⟨n, hn⟩ := f.fiberGeometry_multiple b hm hmult hty
  exact ⟨n, hn ▸ hty⟩

variable {V : Type*} [Fintype V] (G : SimpleGraph V) (w : V → ℕ)
  (hbal : ∀ v, 2 * w v = ∑ u, if G.Adj v u then w u else 0)

example {v a c : V} (ha : G.Adj v a) (hc : G.Adj v c)
    (hac : a ≠ c) (hheavy : w v < w a) : w a + w c = 2 * w v :=
  IntersectionMatrix.two_neighbors_of_heavier_balance G w hbal ha hc hac hheavy

end EllipticFiberGraphTests

section DefectOneParameterTests

open Function Filter
open scoped Topology

variable {E X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] [IsManifold 𝓘(ℂ) ∞ Y]
  [T2Space X] [T2Space Y] {S : Set X} {ν : Y → X}
  (h : IsCurveNormalization E S ν) (d : finrank ℂ E = 2)
  (ha : IsAnalyticHypersurface E S) (x : X) (hd : h.delta x = 1)

example : ∃ f g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x ∧
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ f x = 0 ∧ g x = 0 ∧
    ∀ y, ν y = x →
      (f ∘ ν =ᶠ[𝓝 y] fun z ↦ curveParameter y z ^ 2) ∧
      (g ∘ ν =ᶠ[𝓝 y] fun z ↦ curveParameter y z ^ 3) := by
  exact h.lift_parameter_square_cube_of_delta_one d ha x hd

example (hc : Nat.card ↥(ν ⁻¹' {x}) = 1) (y : Y) (hy : ν y = x)
    {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x) (hf0 : f x = 0) :
    ∃ g : Y → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g y ∧
      ∀ᶠ z in 𝓝 y, f (ν z) = curveParameter y z ^ 2 * g z := by
  have hz := h.mfderiv_eq_zero_of_one_branch d ha x hd hc y hy
  apply h.pullback_parameter_square_dvd y hz
  · simpa [hy] using hf
  · simpa [hy] using hf0

example (hc : Nat.card ↥(ν ⁻¹' {x}) = 1) (y : Y) (hy : ν y = x) :
    ∃ f g : X → ℂ,
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun z ↦ (f z,g z)) x ∧
      f x = 0 ∧ g x = 0 ∧
      (f ∘ ν =ᶠ[𝓝 y] fun z ↦ curveParameter y z ^ 2) ∧
      (g ∘ ν =ᶠ[𝓝 y] fun z ↦ curveParameter y z ^ 3) := by
  obtain ⟨f,g,hcoord,hf0,hg0,hlifts⟩ :=
    h.exists_square_cube_coordinates_of_one_branch d ha x hd hc y hy
  exact ⟨f,g,hcoord,hf0,hg0,(hlifts y hy).1,(hlifts y hy).2⟩

example (hc : Nat.card ↥(ν ⁻¹' {x}) = 1) : IsOrdinaryCuspAt E S x :=
  h.cusp_of_one_branch_delta_one d ha x hd hc

example (hcusp : IsOrdinaryCuspAt E S x) : ¬IsOrdinaryDoublePointAt E S x := hcusp.not_node

example (hshape : IrreducibleFiberShape E S .II) :
    ∃ x, IsOrdinaryCuspAt E S x ∧ HasConnectedNormalizationBranches E S x 1 := by
  cases hshape with
  | cusp x _ _ hc hn => exact ⟨x,hc,hn⟩

end DefectOneParameterTests

section ZeroBettiCurveTests

open Function Filter Set IsManifold Module
open scoped ContDiff Manifold Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
  {S T : Set X} (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
  (hiS : IsIrreducibleAnalyticSubset E S) (hiT : IsIrreducibleAnalyticSubset E T)

example : Disjoint S T ∨ S = T := by
  by_cases h : S = T
  · exact .inr h
  · exact .inl (hS.disjoint_of_irreducible_bettiNumber_eq_zero d hb hT hiS hiT h)

example : IsSmoothHypersurface ℂ E S ∨
    ∃ x, IsOrdinaryCuspAt E S x ∨ IsOrdinaryDoublePointAt E S x := by
  obtain ⟨Y,_,_,_,_,_,_,ν,hν,hcase⟩ :=
    hS.exists_normalization_local_models_of_bettiNumber_eq_zero d hb hiS
  rcases hcase with ⟨hs,_⟩ | ⟨_,x,⟨_,_,_,hc⟩,_⟩
  · exact .inl hs
  · rcases hc with ⟨_,hc⟩ | ⟨_,hn⟩
    · exact .inr ⟨x,.inl hc⟩
    · exact .inr ⟨x,.inr hn⟩

example (h : IsClassVII E X) :
    finrank ℂ (holomorphicCohomology E X 1) = 1 ∧ structureEulerChar E X = 0 :=
  ⟨h.irregularity_and_euler.1,h.irregularity_and_euler.2.2⟩

end ZeroBettiCurveTests

section TorsionRestrictionTests

open Function Set IsManifold Module LineCocycle
open scoped ContDiff Manifold Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι κ : Type*} {F : LineCocycle E X ι} {T : LineCocycle E X κ} {s : F.sections}

example (hVII : IsClassVII E X) (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 0) (hs : s ≠ 0) (hc : T.firstChern = 0)
    (ho : orderOf T.picardClass = 3)
    (hT : 0 < finrank ℂ (moduleCohomology (divisorModule s T) 0)) :
    finrank ℂ (moduleCohomology (divisorModule s (T.power (-1))) 0) = 0 := by
  by_contra h
  exact LineCocycle.not_both_torsion_restrictions d hb ha hVII.irregularity_and_euler.2.2
    hs hc ho ⟨hT, Nat.pos_of_ne_zero h⟩

end TorsionRestrictionTests

section ClassVIICurveSmoothTests

open Function Set IsManifold Module
open scoped ContDiff Manifold Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {S : Set X} {ν : B → X}

example (hν : IsCurveNormalization E S ν) (hS : IsAnalyticHypersurface E S)
    (hi : IsIrreducibleAnalyticSubset E S) (hVII : IsClassVII E X)
    (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    curveGenus B ≠ 0 := hν.genus_ne_zero_of_classVII hS hi hVII ha hb

example (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) : IsSmoothHypersurface ℂ E S :=
  hS.smooth_of_classVII hi hVII ha hb

example (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y)
      (_ : IsManifold 𝓘(ℂ) ∞ Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : ConnectedSpace Y) (ν : Y → X), IsCurveNormalization E S ν ∧
      IsSmoothHypersurface ℂ E S ∧ curveGenus Y = 1 :=
  hS.exists_smooth_genus_one_normalization_of_classVII hi hVII ha hb

end ClassVIICurveSmoothTests

section ClassVIIEllipticTests

open Function Set IsManifold Module
open scoped ContDiff Manifold Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}

example (hVII : IsClassVII E X) (f : IsEllipticFibration E p)
    (hm : IsRelativelyMinimal E p) :
    (multipleFiberList f.holomorphic f.surjective).length ≤ 3 := by
  rcases hVII.elliptic_multipleFiber_cases f hm with h | ⟨k,_,h⟩ | h | h | h
  · omega
  all_goals have hh := h.length_eq; simp at hh; omega

example (hVII : IsClassVII E X) (f : IsEllipticFibration E p)
    (hm : IsRelativelyMinimal E p) (b : B) :
    curveGenus B = 0 ∧ IsSmoothHypersurface ℂ E (p ⁻¹' {b}) :=
  ⟨(hVII.elliptic_base_and_smooth_fibers f hm).1,
    (hVII.elliptic_base_and_smooth_fibers f hm).2 b⟩

end ClassVIIEllipticTests

section ClassVIICurveRestrictionTests

open Function Set IsManifold Module LineCocycle
open scoped ContDiff Manifold Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

example (hr : F.IsReducedSection s S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    Injective (LineCocycle.divisorCohomologyMap s 1) :=
  (hr.restriction_and_adjoint_of_classVII hi hVII ha hb).1

example (hr : F.IsReducedSection s S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    Subsingleton (((F.power (-1)).homLine (canonicalLine E X)).sections) :=
  (hr.restriction_and_adjoint_of_classVII hi hVII ha hb).2.2

end ClassVIICurveRestrictionTests

section ClassVIICurveCountTests

open Function Set IsManifold Module LineCocycle
open scoped ContDiff Manifold Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S T : Set X}

example (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0) :
    {S : Set X | IsAnalyticHypersurface E S ∧ IsIrreducibleAnalyticSubset E S}.encard ≤ 2 :=
  hVII.irreducible_curves_encard_le_two ha hb

example (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hiS : IsIrreducibleAnalyticSubset E S)
    (hT : IsAnalyticHypersurface E T) (hiT : IsIrreducibleAnalyticSubset E T) (hne : S ≠ T) :
    ((canonicalLine E X).tensor (hS.reducedLine.tensor hT.reducedLine)).IsTrivial :=
  hVII.anticanonical_of_two_irreducible_curves ha hb hS hiS hT hiT hne

end ClassVIICurveCountTests

section ClassVIICommonTransitionTests

open TopologicalSpace CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology ANNS.LineClass

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {U : X → Opens X}

example (hU : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1) (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (c : ℂ) : ∃ L : LineCocycle E X X, L.domain = U ∧
      ∀ i j (x : (meet (X := TopCat.of X) U ![i,j] : Opens X)) (s : X → ℂ),
        L.coeff s j x = Complex.exp ((-c * (integralCechTransition z i j x : ℂ)) * period) *
          L.coeff s i x := by
  obtain ⟨L,_,hdom,_,hfactor⟩ := exists_line_of_scaled_integral_cocycle (E := E) hU hu z hz c
  refine ⟨L,hdom,?_⟩
  intro i j x s
  have hi : x.val ∈ L.domain i := by rw [hdom]; exact x.property 0
  have hj : x.val ∈ L.domain j := by rw [hdom]; exact x.property 1
  rw [L.coeff_change s hi hj, hfactor i j x]

example (c : ℂ) : Complex.exp ((-c * (3 : ℂ)) * period) =
    (Complex.exp ((-c * period) / (2 : ℂ))) ^ (6 : ℤ) := by
  simpa using signed_exp_transition_root 2 (by decide) c 3

section TwoPicardClasses

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0) (a b : PicardGroup E X) :
    ∃ (m : ℕ), 0 < m ∧ ∃ (V : X → Opens X) (L₁ L₂ : LineCocycle E X X),
      L₁.domain = V ∧ L₂.domain = V ∧ L₁.picardClass = a ^ m ∧ L₂.picardClass = b ^ m := by
  obtain ⟨_,V,_,_,_,_,m,hm,_,_,h⟩ := hVII.exists_common_root_transition_models hb
  obtain ⟨_,_,L₁,_,_,h₁,hV₁,_,_⟩ := h a
  obtain ⟨_,_,L₂,_,_,h₂,hV₂,_,_⟩ := h b
  exact ⟨m,hm,V,L₁,L₂,hV₁,hV₂,h₁,h₂⟩

end TwoPicardClasses

end ClassVIICommonTransitionTests

section ClassVIITwoFlatFramesTests

open Function Set IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {ι : Type*}
  {L L₁ L₂ : LineCocycle E X ι} {U : X → Opens X}
  {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}

example (D : IntegralFlatFrames L U z m) (s : L.sections) (i j : X)
    (y : (D.cover i ⊓ D.cover j : Opens X)) :
    D.coefficient s j (Opens.inclusion inf_le_right y) =
      frameTransition L D.frame i j y * D.coefficient s i (Opens.inclusion inf_le_left y) :=
  D.coefficient_change s i j y

example (D : IntegralFlatFrames L U z m) (s : L.sections) (i : X) (y : D.cover i) :
    D.coefficient s i y = 0 ↔ s.val y.val = 0 := D.coefficient_eq_zero_iff s i y

example (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0) :
    ∃ (U : X → Opens X) (z : A (GX (TopCat.of X) ℤ) U 1) (m : ℕ), 0 < m ∧
      ∃ (D₁ : IntegralFlatFrames L₁ U z m) (D₂ : IntegralFlatFrames L₂ U z m),
        D₁.cover = D₂.cover := by
  obtain ⟨_,U,_,_,z,_,m,hm,_,_,h⟩ := hVII.exists_two_common_flat_frames (ι := ι) hb
  obtain ⟨_,_,D₁,D₂,he,_,_⟩ := h L₁ L₂
  exact ⟨U,z,m,hm,D₁,D₂,he⟩

end ClassVIITwoFlatFramesTests

section FlatMultiplierNormTests

open Function Set IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ} {U : X → Opens X}
  {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}

example (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
    (hcover : D.cover = Q.cover) (hm : 0 < m)
    (s : L.sections) (t : K.sections) (hs : s ≠ 0) (ht : t ≠ 0)
    (y w : X) (hy : s.val y = 0) (hw : t.val w = 0) :
    (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖) :=
  D.norm_multipliers_same_side Q hcover hm s t hs ht y w hy hw

end FlatMultiplierNormTests

section FlatJacobianTests

open Function Set IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E) (s : L.sections) (t : K.sections)

example (i : X) (x : D.cover i) :
    (D.globalWedge Q hcover k s t).val x.val = (D.localWedge Q hcover k s t i).val x :=
  D.globalWedge_apply Q hcover k s t i x

example (i : X) (x : D.cover i)
    (h : (D.globalWedge Q hcover k s t).val x.val ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ (D.localCoordinates Q hcover s t i) x :=
  D.localCoordinates_isLocalDiffeomorphAt Q hcover k s t i x h

example (i : X) (x : D.cover i) (h : ∀ y, s.val y ≠ 0 ∨ t.val y ≠ 0) :
    D.localCoordinates Q hcover s t i x ≠ 0 := D.localCoordinates_ne_zero Q hcover s t i x h

end FlatJacobianTests

section ClassVIIActualWedgeTests

open Function Set IsManifold Module TopologicalSpace
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S T : Set X}
  (hS : IsAnalyticHypersurface E S) (hT : IsAnalyticHypersurface E T)
  (hiS : IsIrreducibleAnalyticSubset E S) (hiT : IsIrreducibleAnalyticSubset E T)
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
  (hne : S ≠ T) {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames hS.reducedLine U z m) (Q : IntegralFlatFrames hT.reducedLine U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)

example (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    D.globalWedge Q hcover k hS.reducedSection hT.reducedSection ≠ 0 :=
  IsClassVII.two_curve_globalWedge_ne_zero hS hT hiS hiT hVII ha hb hne D Q hcover k hm hu hz hperiod

end ClassVIIActualWedgeTests

section FlatPairCoverTests

open Function Set TopologicalSpace
open scoped Manifold
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover)

example : IsCoveringMap ((D.pairCocycle Q hcover).projection
    (F := IntegralFlatFrames.PairMultiplierGroup D Q)) :=
  D.pairCocycle_isCoveringMap Q hcover

example (i j : X) {x : X} (hi : x ∈ D.cover i) (hj : x ∈ D.cover j) :
    (D.pairCocycle Q hcover).transition i j x =
      WithTopology.toTopology ⊥ (D.pairedFrameTransition Q hcover i j ⟨x, hi, hj⟩) :=
  D.pairCocycle_transition Q hcover i j hi hj

example (s : L.sections) (t : K.sections) (i j : X)
    (y : (D.cover i ⊓ D.cover j : Opens X))
    (h : commonPowerMultipliers (Units.mk0 D.multiplier D.multiplier_ne_zero)
      (Units.mk0 Q.multiplier Q.multiplier_ne_zero) m) :
    let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
    let g := D.pairedFrameTransition Q hcover i j y
    ((((h * g).val.1 : ℂ) * D.coefficient s i (Opens.inclusion inf_le_left y)),
      (((h * g).val.2 : ℂ) * Q'.coefficient t i (Opens.inclusion inf_le_left y))) =
    (((h.val.1 : ℂ) * D.coefficient s j (Opens.inclusion inf_le_right y)),
      ((h.val.2 : ℂ) * Q'.coefficient t j (Opens.inclusion inf_le_right y))) :=
  D.pairedFrameTransition_glue Q hcover s t i j y h

end FlatPairCoverTests

section FlatPairDevelopingTests

open Function Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (s : L.sections) (t : K.sections)

example (i : X) (x : D.cover i) (h : IntegralFlatFrames.PairMultiplierGroup D Q) :
    D.developingMap Q hcover s t ((D.pairCocycle Q hcover).chartLift i (x,h)) =
      D.developingChart Q hcover s t i x h :=
  D.developingMap_chart Q hcover s t i x h

example (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (k : Basis (Fin 2) ℂ E)
    (hw : ∀ x, (D.globalWedge Q hcover k s t).val x ≠ 0) :
    IsLocalHomeomorph (D.puncturedDevelopingMap Q hcover s t hdisj) :=
  D.puncturedDevelopingMap_isLocalHomeomorph Q hcover s t hdisj k hw

end FlatPairDevelopingTests

section FlatPairProperTests

open Function Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X]
  {ι κ : Type*} {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (s : L.sections) (t : K.sections)

example (hdisj : ∀ x, s.val x ≠ 0 ∨ t.val x ≠ 0) (hm : 0 < m)
    (hside : (‖D.multiplier‖ < 1 ∧ ‖Q.multiplier‖ < 1) ∨
      (1 < ‖D.multiplier‖ ∧ 1 < ‖Q.multiplier‖))
    (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.globalWedge Q hcover k s t).val x ≠ 0) :
    IsCoveringMap (D.puncturedDevelopingMap Q hcover s t hdisj) :=
  D.puncturedDevelopingMap_isCoveringMap Q hcover s t hdisj hm hside k hw

example {r : ℝ} (hr : 0 < r) (a : ℝ) : Continuous (weightedPairHeight r a) :=
  weightedPairHeight_continuous hr a

end FlatPairProperTests

section ClassVIITwoCurveCoverTests

open Function Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S T : Set X}
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0) (hb : bettiNumber X 2 = 0)
  (hS : IsAnalyticHypersurface E S) (hiS : IsIrreducibleAnalyticSubset E S)
  (hT : IsAnalyticHypersurface E T) (hiT : IsIrreducibleAnalyticSubset E T) (hne : S ≠ T)

example :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X :=
  hVII.hasPuncturedCover_of_two_irreducible_curves ha hb hS hiS hT hiT hne

end ClassVIITwoCurveCoverTests

section LightweightTorsionNumbersTests

open Function Set TopologicalSpace IsManifold Module TauCeti
open scoped ContDiff Manifold Topology ENat TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

example (h : IsK3Surface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 24 ↔ bettiNumber X 2 = 22 :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using h.eulerChar_eq_twentyFour_iff

example (h : IsEnriquesSurface E X) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 12 ↔ bettiNumber X 2 = 10 :=
  by
    let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    simpa only [topologicalEulerChar_eq_eulerChar] using h.eulerChar_eq_twelve_iff

example {ι : Type*} (A : LineCocycle E X ι) (m : ℤ) :
    finrank ℂ ((A.power m).homLine A).sections = finrank ℂ (A.power (1 - m)).sections :=
  LineCocycle.finrank_homLine_power_self A m

end LightweightTorsionNumbersTests

section SphereFiberRealPeriodTests

open Function Set TopologicalSpace IsManifold
open CategoryTheory ANNS.AlgebraicTopology ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.TopologicalComparison
open scoped Topology RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X] {p : X → RiemannSphere}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hsurj : Surjective p)
  (hc : ∀ b, (∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) →
    IsPreconnected (p ⁻¹' {b}))

example (v : Hs (GX (TopCat.of X) ℤ) 1) (hv : integralHolomorphicClass E X 1 v ≠ 0)
    (b : RiemannSphere) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) ℝ 1
      (Sheaf.H.map (coefficient (TopCat.of X) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v) ≠ 0 :=
  integralPeriod_realRestriction_ne_zero_sphere hp hsurj hc v hv b

end SphereFiberRealPeriodTests

section GenusZeroFiberRealPeriodTests

open Function Set TopologicalSpace IsManifold
open CategoryTheory ANNS.AlgebraicTopology ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison ANNS.ChapterII.OrderedCech.TopologicalComparison
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [ConnectedSpace X] [CompactSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hg : curveGenus B = 0)

example (v : Hs (GX (TopCat.of X) ℤ) 1) (hv : integralHolomorphicClass E X 1 v ≠ 0)
    (b : B) :
    BaseMap.pullConstant (Trace.incl (X := TopCat.of X) (p ⁻¹' {b})) ℝ 1
      (Sheaf.H.map (coefficient (TopCat.of X) (Int.castRingHom ℝ).toAddMonoidHom.toIntLinearMap) 1 v) ≠ 0 :=
  genusZero_integralPeriod_realRestriction_ne_zero hp hs hc hg v hv b

end GenusZeroFiberRealPeriodTests

section TwoFiberCoverTests

open Function Filter Set TopologicalSpace IsManifold Module Topology
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open ComplexGeometry.LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hc : ∀ b, IsPreconnected (p ⁻¹' {b})) (hg : curveGenus B = 0)
  (a b : B) (hab : a ≠ b) (s : L.sections) (t : K.sections)
  (hsa : ∀ x, s.val x = 0 ↔ p x = a) (htb : ∀ x, t.val x = 0 ↔ p x = b)
  (hsm : IsSmoothHypersurface ℂ E (p ⁻¹' {a})) (htrans : IsTransverseSection s)
  (htriv : ((canonicalLine E X).tensor (L.tensor K)).IsTrivial)

include D Q hcover hp hs hc hg hab hsa htb hsm htrans htriv in
example (hm : 0 < m) (hu : iSup U = ⊤)
    (hz : d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (hperiod : integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)) ≠ 0) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [finrank_eq_card_basis k]; simp)
    HasPuncturedCover E X := by
  exact D.hasPuncturedCover_of_two_fiber_sections Q hcover k hp hs hc hg a b hab s t hsa htb hsm htrans htriv hm hu hz hperiod

end TwoFiberCoverTests

section WeightedPicardTests

open ComplexGeometry.LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Fin 2 → Type*}
  (L : ∀ j, LineCocycle E X (ι j)) (m : Fin 2 → ℕ)

example : (weightedTensor L m).picardClass =
    (L 0).picardClass ^ m 0 * (L 1).picardClass ^ m 1 := by
  simpa [Fin.prod_univ_two] using picardClass_weightedTensor L m

end WeightedPicardTests

section TwoPrimitiveFibersTests

open Function Set TopologicalSpace IsManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
  (hg : curveGenus B = 0) (hχ : structureEulerChar E X = 0)
  (a b : B) (hab : a ≠ b)
  (hsub : multipleFiberValues f.holomorphic f.surjective ⊆ {a,b})

example : ((canonicalLine E X).tensor ((primitiveFiberLine f.holomorphic f.surjective a).tensor
      (primitiveFiberLine f.holomorphic f.surjective b))).IsTrivial :=
  f.twoPrimitiveFibers_anticanonical hm hg hχ a b hab hsub

end TwoPrimitiveFibersTests

section ClassVIIEllipticTwoMultipleCoverTests

open Function Set TopologicalSpace IsManifold

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [ConnectedSpace B] [CompactSpace B] [Nontrivial B]
  {p : X → B} (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0)
  (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)
  (hcard : (multipleFiberList f.holomorphic f.surjective).length ≤ 2)

example :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X :=
  hVII.hasPuncturedCover_of_elliptic_two_multiples hb f hm hcard

end ClassVIIEllipticTwoMultipleCoverTests

section HolomorphicLiftGermTests

open TopologicalSpace CategoryTheory Opposite
open scoped Topology

example (x : ℂ) : ∃ y : HolomorphicLiftSpace ℂ (id : ℂ → ℂ) id,
    holomorphicLiftBase ℂ id id y = x ∧ holomorphicLiftValue ℂ id id y = x := by
  let U : Opens ℂ := ⊤
  let s := holomorphicLiftSection ℂ (id : ℂ → ℂ) id U Subtype.val contMDiff_subtypeVal
    (fun _ ↦ rfl)
  let y := holomorphicLiftGerm ℂ (id : ℂ → ℂ) id U x (Opens.mem_top x) s
  refine ⟨y, rfl, ?_⟩
  exact holomorphicLiftValue_germ (id : ℂ → ℂ) id U x (Opens.mem_top x) s

end HolomorphicLiftGermTests

section CoveringGermBranchTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter Polynomial IsManifold
open scoped Topology

variable {X : TopCat} (F : TopCat.Sheaf (Type) X) {ι : Type}
  (U : Opens X) (hU : IsPreconnected (U : Set X))
  (s : ι → F.presheaf.obj (op U))
  (hbij : ∀ x (hx : x ∈ U), Bijective (fun i ↦ F.presheaf.germ U x hx (s i)))

example (x : X) (hx : x ∈ U) : Bijective (F.presheaf.germ U x hx) :=
  connected_germ_bijective_of_branches F U hU s hbij x hx

example : ∃ ζ : ℂ, ζ ^ 2 = 1 ∧ (fun y : ℂ ↦ -y) =ᶠ[𝓝 (0 : ℂ)] (fun y ↦ ζ * y) := by
  apply eventuallyEq_root_mul_of_pow_eq (x := (0 : ℂ)) (m := 2) (by decide)
    (contMDiffAt_id.neg) contMDiffAt_id
  exact Eventually.of_forall (fun y ↦ by ring)

end CoveringGermBranchTests

section PrimitiveFiberPowerTests

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)
  {x : X} (hx : p x = b)

example : ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = 0 ∧
      (¬ ∀ᶠ y in 𝓝 x, g y = 0) ∧ ∀ᶠ y in 𝓝 x,
        curveParameter b (p y) = g y ^ fiberMultiplicity hp hs b :=
  primitiveFiber_local_power hp hs b hx

end PrimitiveFiberPowerTests

section FiberLiftPowerBranchesTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B} {q : D → B} {b : B} (A : FiberPowerCharts q b) (U : Opens X) (m : ℕ)
  (H : FiberLiftPowerData E p A U m)

example (x : U) : Bijective (H.branchGerm x) := H.branchGerm_bijective x

end FiberLiftPowerBranchesTests

section MatchedFiberCoverTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)

include hp hs hq hqclosed hqsurj hf hmatch in
/-- A curve map with matching local multiplicities gives a covering by germs of local lifts. -/
example :
    IsCoveringMap (holomorphicLiftBase E p q) ∧ Surjective (holomorphicLiftBase E p q) := by
  exact holomorphicLiftBase_covering_of_matchedMultiplicity hp hs hq hqclosed hqsurj hf hmatch

end MatchedFiberCoverTests

section HolomorphicLiftValueTests

open IsManifold
open scoped ContDiff Manifold Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace D] [ChartedSpace ℂ D] (p : X → B) (q : D → B)
  (hπ : IsCoveringMap (holomorphicLiftBase E p q))

example :
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) :=
      isManifold_liftAtlas hπ.isLocalHomeomorph
    ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (holomorphicLiftValue E p q) :=
  holomorphicLiftValue_contMDiff_of_cover p q hπ

end HolomorphicLiftValueTests

section PrimitiveRegularFiberPowerTests

open Function Filter Set TopologicalSpace IsManifold
open scoped Topology

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p) (b : B)
  {x : X} (hx : p x = b) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  (hc : IsConnected (p ⁻¹' {b}))
  (hr : hypersurfaceRegularLocus E (p ⁻¹' {b}) = p ⁻¹' {b})

example : ∃ g : X → ℂ, ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x ∧ g x = 0 ∧
    Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) g x) ∧ (¬ ∀ᶠ y in 𝓝 x, g y = 0) ∧
    ∀ᶠ y in 𝓝 x, curveParameter b (p y) = g y ^ fiberMultiplicity hp hs b :=
  primitiveFiber_local_regular_power hp hs b hx e hc hr

end PrimitiveRegularFiberPowerTests

section PrescribedPowerDataTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)
  (x : X) (g : X → ℂ) (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x)
  (hpow : ∀ᶠ y in 𝓝 x, curveParameter (p x) (p y) = g y ^ fiberMultiplicity hp hs (p x))

example : ∃ (U : Opens X), x ∈ U ∧ IsPreconnected (U : Set X) ∧
    ∃ (b : B) (m : ℕ) (A : FiberPowerCharts q b) (H : FiberLiftPowerData E p A U m),
      ∀ y : U, H.coordinate y = g y.val :=
  exists_powerData_of_local_power hp hs hq hqclosed hf hmatch x g hg hpow


example : ∃ (U : Opens X), x ∈ U ∧ IsPreconnected (U : Set X) ∧
    ∃ (A : FiberPowerCharts q (p x))
      (H : FiberLiftPowerData E p A U (fiberMultiplicity hp hs (p x))),
      ∀ y : U, H.coordinate y = g y.val :=
  exists_powerData_of_local_power_at hp hs hq hqclosed hf hmatch x g hg hpow

end PrescribedPowerDataTests

section MatchedLiftSubmersionTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)
  (hπ : IsCoveringMap (holomorphicLiftBase E p q))
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))


include hp hs hq hqclosed hf hmatch e hc hsm in
example :
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) :=
      isManifold_liftAtlas hπ.isLocalHomeomorph
    ∀ y, Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) (holomorphicLiftValue E p q) y) :=
  holomorphicLiftValue_submersive_of_smoothFibers hp hs hq hqclosed hf hmatch hπ e hc hsm

end MatchedLiftSubmersionTests

section MatchedRegularFiberTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)


include hq hqclosed hf hmatch in
example (x : X) (hm : fiberMultiplicity hp hs (p x) = 1) (i : ↥(q ⁻¹' {p x})) :
    ∃! y : HolomorphicLiftSpace E p q,
      holomorphicLiftBase E p q y = x ∧ holomorphicLiftValue E p q y = i.val :=
  existsUnique_lift_point_of_multiplicity_one hp hs hq hqclosed hf hmatch x hm i

end MatchedRegularFiberTests

section LiftFiberHomeomorphTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)


include hp hs hq hqclosed hqsurj hf hmatch in
example (b : B) (hm : fiberMultiplicity hp hs b = 1) (d : D) (hqd : q d = b) :
    ∃ e : ↥(holomorphicLiftValue E p q ⁻¹' {d}) ≃ₜ ↥(p ⁻¹' {b}),
      ∀ y, (e y).val = holomorphicLiftBase E p q y.val :=
  liftValue_fiber_homeomorph hp hs hq hqclosed hqsurj hf hmatch b hm d hqd

end LiftFiberHomeomorphTests

section MatchedLiftConnectedTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [PreconnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Surjective p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity hp hs b)
  (e : E ≃ₗ[ℂ] ℂ × ℂ) (hc : ∀ b, IsConnected (p ⁻¹' {b}))
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))
  (hreg : ∃ b, ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))


include hp hs hq hqclosed hqsurj hf hmatch e hc hsm hreg in
example :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity hp hs hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    (∀ d, IsConnected (holomorphicLiftValue E p q ⁻¹' {d})) ∧ ConnectedSpace (HolomorphicLiftSpace E p q) :=
  holomorphicLiftValue_connected hp hs hq hqclosed hqsurj hf hmatch e hc hsm hreg

end MatchedLiftConnectedTests

section MatchedLiftEllipticTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (f : IsEllipticFibration E p)
  (ha : algebraicDimension E X ≤ 1)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b)
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))


include f ha hq hqclosed hqsurj hf hmatch hsm in
example :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    IsEllipticFibration E (holomorphicLiftValue E p q) :=
  matchedLift_isEllipticFibration f ha hq hqclosed hqsurj hf hmatch hsm

include f ha hq hqclosed hqsurj hf hmatch hsm in
example :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    letI : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
    letI : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
    letI : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
    letI : Nontrivial D := hqsurj.nontrivial
    let F := matchedLift_isEllipticFibration f ha hq hqclosed hqsurj hf hmatch hsm
    multipleFiberValues F.holomorphic F.surjective = ∅ :=
  matchedLift_multipleFiberValues_eq_empty f ha hq hqclosed hqsurj hf hmatch hsm

end MatchedLiftEllipticTests

section MatchedLiftClassVIITests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (f : IsEllipticFibration E p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b)
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0)


omit [CompactSpace D] in
include f hq hqclosed hqsurj hf hmatch hsm hVII ha hb in
example :
    let hπ := (holomorphicLiftBase_covering_of_matchedMultiplicity f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch).1
    letI : ChartedSpace E (HolomorphicLiftSpace E p q) := liftAtlas E hπ.isLocalHomeomorph
    letI : IsManifold 𝓘(ℂ,E) ∞ (HolomorphicLiftSpace E p q) := isManifold_liftAtlas hπ.isLocalHomeomorph
    letI : T2Space (HolomorphicLiftSpace E p q) := t2Space_of_coveringMap hπ
    letI : CompactSpace (HolomorphicLiftSpace E p q) := compactSpace_holomorphicLiftSpace f.holomorphic f.surjective hq hqclosed hqsurj hf hmatch
    letI : ConnectedSpace (HolomorphicLiftSpace E p q) := matchedLift_connectedSpace f hq hqclosed hqsurj hf hmatch hsm
    IsClassVII E (HolomorphicLiftSpace E p q) ∧ algebraicDimension E (HolomorphicLiftSpace E p q) = 1 ∧
      bettiNumber (HolomorphicLiftSpace E p q) 2 = 0 :=
  matchedLift_classVII f hq hqclosed hqsurj hf hmatch hsm hVII ha hb

end MatchedLiftClassVIITests

section MatchedLiftPuncturedTests

open CategoryTheory Opposite TopologicalSpace Function Set Filter IsManifold
open Module TauCeti.RiemannSurface
open scoped Topology

variable {E X D B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace D] [ChartedSpace ℂ D] [IsManifold 𝓘(ℂ) ∞ D] [T2Space D] [CompactSpace D] [ConnectedSpace D]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B] [Nontrivial B]
  {p : X → B} {q : D → B} (f : IsEllipticFibration E p)
  (hq : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ q) (hqclosed : IsClosedMap q) (hqsurj : Surjective q)
  (hf : ∀ b : B, (q ⁻¹' {b}).Finite)
  (hmatch : ∀ (b : B) (i : ↥(q ⁻¹' {b})),
    localMultiplicity q i.val = fiberMultiplicity f.holomorphic f.surjective b)
  (hsm : ∀ b, IsSmoothHypersurface ℂ E (p ⁻¹' {b}))
  (hVII : IsClassVII E X) (ha : algebraicDimension E X = 1) (hb : bettiNumber X 2 = 0)


include f hq hqclosed hqsurj hf hmatch hsm hVII ha hb in
example :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X :=
  hasPuncturedCover_of_matchedLift f hq hqclosed hqsurj hf hmatch hsm hVII ha hb

end MatchedLiftPuncturedTests

section SphereFractionTests

open Function Filter IsManifold
open scoped Topology RiemannSphere

variable (f g : ℂ → ℂ)
  (hf : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ f) (hg : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g)
  (hn : ∀ z, f z ≠ 0 ∨ g z ≠ 0)
  (hinf : ∃ h : ℂ → RiemannSphere, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ h 0 ∧
    ∀ᶠ (w : ℂ) in 𝓝 (0 : ℂ), sphereFractionMap f g (RiemannSphere.reciprocal ↑w) = h w)

include hf hg hn hinf in
example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (sphereFractionMap f g) :=
  contMDiff_sphereFractionMap f g hf hg hn hinf

end SphereFractionTests

section DihedralSphereMapTests

open Filter IsManifold
open ComplexGeometry.RiemannSphere
open scoped Topology RiemannSphere

example : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (dihedralSphereMap 5) :=
  contMDiff_dihedralSphereMap 5 (by decide)

example : dihedralSphereMap 5 infinity = ↑(1 : ℂ) := dihedralSphereMap_infinity 5

example : ∀ᶠ (w : ℂ) in 𝓝 (0 : ℂ),
    dihedralSphereMap 5 (reciprocal ↑w) = dihedralSphereMap 5 ↑w :=
  dihedralSphereMap_reciprocal_eventually 5 (by decide)

example : Function.Surjective (dihedralSphereMap 5) :=
  dihedralSphereMap_surjective 5 (by decide)

example (y : RiemannSphere) : (dihedralSphereMap 5 ⁻¹' {y}).Finite :=
  dihedralSphereMap_finite_fiber 5 (by decide) y

end DihedralSphereMapTests

section SphereLocalMultiplicityTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example (q : RiemannSphere → RiemannSphere) (z : ℂ) (h : q ↑z = infinity) :
    localMultiplicity q ↑z = analyticOrderNatAt (fun w : ℂ ↦ atInfinity (q ↑w)) z :=
  localMultiplicity_sphere_finite_infinity q z h

example (q : RiemannSphere → RiemannSphere) (v : ℂ) (h : q infinity = ↑v) :
    localMultiplicity q infinity =
      analyticOrderNatAt (fun w : ℂ ↦ affine (q (reciprocal ↑w)) - v) 0 :=
  localMultiplicity_sphere_infinity_finite q v h

end SphereLocalMultiplicityTests

section DihedralOriginTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity (dihedralSphereMap 2) ↑(0 : ℂ) = 2 :=
  dihedralSphereMap_localMultiplicity_zero 2 (by decide)

example : localMultiplicity (dihedralSphereMap 5) infinity = 5 :=
  dihedralSphereMap_localMultiplicity_infinity 5 (by decide)

end DihedralOriginTests

section DihedralRootsTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity (dihedralSphereMap 3) ↑(-1 : ℂ) = 2 :=
  dihedralSphereMap_localMultiplicity_of_pow_eq_neg_one 3 (by decide) (-1) (by norm_num)

example (n : ℕ) (hn : 0 < n) : localMultiplicity (dihedralSphereMap n) ↑(1 : ℂ) = 2 :=
  dihedralSphereMap_localMultiplicity_of_pow_eq_one n hn 1 (by simp)

example (f g : ℂ → ℂ) (a : ℂ) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hf0 : f a = 0) (hfd : deriv f a ≠ 0) (hg0 : g a ≠ 0) :
    localMultiplicity (sphereFractionMap (fun z ↦ (f z)^2) (fun z ↦ (g z)^3)) ↑a = 2 :=
  sphereFractionMap_localMultiplicity_zero_of_simple f g a 2 3 (by decide) hf hg hf0 hfd hg0

end DihedralRootsTests

section DihedralRamificationTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity (dihedralSphereMap 2) ↑(2 : ℂ) = 1 :=
  dihedralSphereMap_localMultiplicity_regular 2 (by decide) 2 (by norm_num) (by norm_num) (by norm_num)

example (n : ℕ) (hn : 0 < n) (x : RiemannSphere)
    (h : dihedralSphereMap n x = ↑(1 : ℂ)) :
    localMultiplicity (dihedralSphereMap n) x = n :=
  by simpa [h] using dihedralSphereMap_localMultiplicity_all n hn x

example (n : ℕ) (hn : 0 < n) (x : RiemannSphere)
    (h : dihedralSphereMap n x = infinity) :
    localMultiplicity (dihedralSphereMap n) x = 2 :=
  by simpa [h] using dihedralSphereMap_localMultiplicity_all n hn x

end DihedralRamificationTests

section Spherical233Tests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity spherical233Map ↑(0 : ℂ) = 3 := by
  have h := spherical233_localMultiplicity_finite 0
  rw [spherical233Map_zero] at h
  simpa using h

example : localMultiplicity spherical233Map infinity = 3 :=
  spherical233Map_localMultiplicity_infinity

example : Function.Surjective spherical233Map := spherical233Map_surjective

example (x : RiemannSphere) (h : spherical233Map x = ↑(0 : ℂ)) :
    localMultiplicity spherical233Map x = 2 :=
  by simpa [h] using spherical233_localMultiplicity_all x

end Spherical233Tests

section Spherical234Tests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity spherical234Map ↑(0 : ℂ) = 4 := by
  have h := spherical234_localMultiplicity_finite 0
  rw [spherical234Map_zero] at h
  simpa using h

example : localMultiplicity spherical234Map infinity = 4 :=
  spherical234Map_localMultiplicity_infinity

example : Function.Surjective spherical234Map := spherical234Map_surjective

example (x : RiemannSphere) (h : spherical234Map x = infinity) :
    localMultiplicity spherical234Map x = 3 :=
  by simpa [h] using spherical234_localMultiplicity_all x

end Spherical234Tests

section Spherical235Tests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example : localMultiplicity spherical235Map ↑(0 : ℂ) = 5 := by
  have h := spherical235_localMultiplicity_finite 0
  rw [spherical235Map_zero] at h
  simpa using h

example : localMultiplicity spherical235Map infinity = 5 :=
  spherical235Map_localMultiplicity_infinity

example : Function.Surjective spherical235Map := spherical235Map_surjective

example (x : RiemannSphere) (h : spherical235Map x = infinity) :
    localMultiplicity spherical235Map x = 3 :=
  by simpa [h] using spherical235_localMultiplicity_all x

end Spherical235Tests

section MultiplicityCompositionTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

example (e : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere) :
    localMultiplicity (e ∘ spherical235Map) infinity = 5 := by
  rw [localMultiplicity_post_diffeomorph spherical235Map e infinity (contMDiff_spherical235Map infinity)]
  exact spherical235Map_localMultiplicity_infinity

end MultiplicityCompositionTests

section ThreePointNormalizationTests

open ComplexGeometry.RiemannSphere
open scoped RiemannSphere

example : ∃ e : RiemannSphere ≃ₘ⟮𝓘(ℂ),𝓘(ℂ)⟯ RiemannSphere,
    e ↑(0 : ℂ) = ↑(0 : ℂ) ∧ e infinity = infinity ∧ e ↑(1 : ℂ) = ↑(1 : ℂ) := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  exact exists_sphere_diffeomorph_three_points hg ↑(0 : ℂ) infinity ↑(1 : ℂ)
    (by simp) (by simp) (by simp)

end ThreePointNormalizationTests

section SphericalThreeValuesTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere Classical

example : ∃ q : RiemannSphere → RiemannSphere, Function.Surjective q ∧
    ∀ x, localMultiplicity q x =
      if q x = ↑(0 : ℂ) then 2 else if q x = infinity then 3
      else if q x = ↑(1 : ℂ) then 5 else 1 := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  obtain ⟨q,_,_,hs,_,hm⟩ := exists_threeValueMap_of_spherical_orders hg
    ↑(0 : ℂ) infinity ↑(1 : ℂ) (by simp) (by simp) (by simp) 3 5
    (Or.inr ⟨rfl,Or.inr (Or.inr rfl)⟩)
  exact ⟨q,hs,hm⟩

example : ∃ q : RiemannSphere → RiemannSphere, Function.Surjective q ∧
    ∀ x, localMultiplicity q x =
      if q x = ↑(0 : ℂ) then 2 else if q x = infinity then 2
      else if q x = ↑(1 : ℂ) then 2 else 1 := by
  have hg : curveGenus RiemannSphere = 0 :=
    (curveGenus_eq_zero_iff_sphere RiemannSphere).mpr ⟨Diffeomorph.refl _ _ _⟩
  obtain ⟨q,_,_,hs,_,hm⟩ := exists_threeValueMap_of_spherical_orders hg
    ↑(0 : ℂ) infinity ↑(1 : ℂ) (by simp) (by simp) (by simp) 2 2
    (Or.inl ⟨rfl,by decide⟩)
  exact ⟨q,hs,hm⟩

end SphericalThreeValuesTests

section MatchedSphericalMapTests

open ComplexGeometry.RiemannSphere TauCeti.RiemannSurface
open scoped RiemannSphere

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] (hs : Function.Surjective p)

example (hg : curveGenus B = 0) (hperm : (multipleFiberList hp hs).Perm [2,2,2]) :
    ∃ q : RiemannSphere → B, Function.Surjective q ∧
      ∀ x, localMultiplicity q x = fiberMultiplicity hp hs (q x) := by
  obtain ⟨q,_,_,hq,_,hm⟩ := exists_matched_spherical_three_map hp hs hg 2 2 hperm
    (Or.inl ⟨rfl,by decide⟩)
  exact ⟨q,hq,hm⟩

end MatchedSphericalMapTests

section ClassVIIAlgebraicOnePuncturedTests

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]

example (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0)
    (ha : algebraicDimension E X = 1) :
    letI : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X :=
  hVII.hasPuncturedCover_of_algebraicDimension_one hb ha

end ClassVIIAlgebraicOnePuncturedTests


section OneCurveNormalTorsionTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι κ : Type} {F : LineCocycle E X ι} {T : LineCocycle E X κ}
  {s : F.sections} {S : Set X}

example (d : finrank ℂ E = 2) (hb : bettiNumber X 2 = 0)
    (hχ : structureEulerChar E X = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hsm : IsSmoothHypersurface ℂ E S)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (Y : CompactNormalization E S) (htinf : ¬ IsOfFinOrder T.picardClass)
    (hc : T.firstChern = 0) (ht : (T.pullback Y.holomorphic).IsTrivial) :
    (F.pullback Y.holomorphic).IsTorsion :=
  hr.normal_isTorsion_of_infinite_order d hb hχ hs hS hi hsm hunique Y htinf hc ht

end OneCurveNormalTorsionTests


section ClassVIIUniqueCurveNormalTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X] {S : Set X}

example (hS : IsAnalyticHypersurface E S) (hi : IsIrreducibleAnalyticSubset E S)
    (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0)
    (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S) :
    ∃ Y : CompactNormalization E S, (hS.reducedLine.pullback Y.holomorphic).IsTorsion :=
  hS.exists_normal_torsion_of_classVII hi hVII ha hb hunique

end ClassVIIUniqueCurveNormalTests


section ClassVIIMinimalNormalPowerTests

open Module LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

example (hVII : IsClassVII E X) (ha : algebraicDimension E X = 0)
    (hb : bettiNumber X 2 = 0) (hs : s ≠ 0) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (hS : S.Nonempty) (Y : CompactNormalization E S)
    (htor : (F.pullback Y.holomorphic).IsTorsion)
    (u : (trivial E X).cohomology 1) (hu : u ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ powerSectionCohomologyMap F s n 1 u = 0 ∧
      powerSectionCohomologyMap F s (n - 1) 1 u ≠ 0 :=
  hr.exists_minimal_power_killing hVII ha hb hs hsm hS Y htor u hu

end ClassVIIMinimalNormalPowerTests


section ClassVIINormalCechFrameTests

open Function TopologicalSpace IsManifold CategoryTheory LineCocycle
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {ι : Type*} {F : LineCocycle E X ι} {s : F.sections} {S : Set X}

example (dim : finrank ℂ E = 2) (hr : F.IsReducedSection s S)
    (hsm : IsSmoothHypersurface ℂ E S) (Y : CompactNormalization E S)
    (htor : (F.pullback Y.holomorphic).IsTorsion)
    (m : ℕ) (U : X → Opens X) (hU : ∀ x, x ∈ U x) (hu : iSup U = ⊤)
    (z : A (GX (TopCat.of X) ℤ) U 1)
    (hz : ANNS.ChapterII.OrderedCech.Comparison.d (GX (TopCat.of X) ℤ) U 1 z = 0)
    (c : A (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0)
    (hc : ANNS.ChapterII.OrderedCech.Comparison.d
      (additiveSheaf ((F.power (m + 1 : ℕ)).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s (m + 1)) 1 z)
    (hprev : powerSectionCohomologyMap F s m 1
      ((moduleCohomologyEquiv 1 (trivialModuleIso E X)).symm
        (integralHolomorphicClass E X 1 (kappa (GX (TopCat.of X) ℤ) 1 hu (cl z hz)))) ≠ 0) :
    ((F.power (m + 1 : ℕ)).pullback Y.holomorphic).IsTrivial := by
  obtain ⟨t,ht,_⟩ := hr.exists_normal_frame_of_first_cech_primitive dim hsm Y htor m U hU hu z hz c hc hprev
  exact ⟨t,ht⟩

end ClassVIINormalCechFrameTests


section ClassVIICechLocalPairTests

open Function TopologicalSpace IsManifold CategoryTheory LineCocycle
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (s : F.sections)
  (c : A (additiveSheaf ((F.power (1 : ℕ)).moduleSheaf)) U 0)
  (hc : ANNS.ChapterII.OrderedCech.Comparison.d
    (additiveSheaf ((F.power (1 : ℕ)).moduleSheaf)) U 0 c =
      cm U (F.integralPowerSheafMap s 1) 1 z)

example (i j : X) (y : (D.cover i ⊓ D.cover j : Opens X)) :
    D.primitiveCoefficient 1 c j (Opens.inclusion inf_le_right y) =
      frameTransition F D.frame i j y *
        (D.primitiveCoefficient 1 c i (Opens.inclusion inf_le_left y) +
          (refinedIntegralTransition U D.cover D.refines z i j y : ℂ) *
            D.coefficient s i (Opens.inclusion inf_le_left y)) := by
  simpa only [pow_one] using D.primitiveCoefficient_change s 1 c hc i j y

end ClassVIICechLocalPairTests

section ClassVIICechJacobianTests

open Function TopologicalSpace IsManifold LineCocycle
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

example (k : Basis (Fin 2) ℂ E) {f g : X → ℂ} {x : X}
    (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f x)
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g x) (a : ℂ) :
    planeWedge k (modelDifferential E ℂ f x)
        (modelDifferential E ℂ (fun y ↦ g y + a * f y ^ 2) x) =
      planeWedge k (modelDifferential E ℂ f x) (modelDifferential E ℂ g x) :=
  planeWedge_shear k hf hg a 2

variable [CompactSpace X] [ConnectedSpace X] {ι : Type*} {K : LineCocycle E X ι} {S : Set X}

example (u : K.sections) (hunique : ∀ Z : Set X, IsAnalyticHypersurface E Z →
      IsIrreducibleAnalyticSubset E Z → Z = S)
    (x : X) (hx : x ∈ S) (hu : u.val x ≠ 0) (y : X) : u.val y ≠ 0 :=
  section_nowhere_zero_of_unique_curve u hunique ⟨x,hx,hu⟩ y

end ClassVIICechJacobianTests

section ClassVIICechShearTests

open scoped Topology

example (a b : ℂˣ) (m : ℕ) (hm : 0 < m) (ha : ‖(a : ℂ)‖ ≠ 1) :
    let _ := commonMultiplierShearAction a b m 1 hm (by decide) ha
    ProperlyDiscontinuousSMul (commonPowerMultipliers a b m) PuncturedComplexPair :=
  commonMultiplierShear_proper a b m 1 hm (by decide) ha

example : (shearComplexPair (1 : ℂˣ) 1 2 (by decide)
    ⟨(1,0), by simp⟩).val = ((1 : ℂ),1) := by
  simp [shearComplexPair]

end ClassVIICechShearTests

section ClassVIICechDevelopingTests

open Function TopologicalSpace IsManifold CategoryTheory LineCocycle
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
open scoped Topology

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] {ι : Type*}
  {F : LineCocycle E X ι} {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames F U z m) (s : F.sections) (n : ℕ) (hn : 0 < n)
  (c : A (additiveSheaf ((F.power n).moduleSheaf)) U 0)
  (hdisj : ∀ (i : X) (x : D.cover i), D.coefficient s i x ≠ 0 ∨ D.primitiveCoefficient n c i x ≠ 0)
  (hm : 0 < m) (ha : ‖D.multiplier‖ ≠ 1)
  (hc : ANNS.ChapterII.OrderedCech.Comparison.d (additiveSheaf ((F.power n).moduleSheaf)) U 0 c =
    cm U (F.integralPowerSheafMap s n) 1 z)

example (k : Basis (Fin 2) ℂ E) (hw : ∀ x, (D.primitiveGlobalWedge k s n c hc).val x ≠ 0) :
    IsCoveringMap (D.shearDevelopingMap s n hn c hdisj hm ha hc) :=
  D.shearDevelopingMap_isCoveringMap s n hn c hdisj hm ha hc k hw

end ClassVIICechDevelopingTests

section ClassVIICurveCoverTests

open Function TopologicalSpace IsManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {S : Set X}

example (hVII : IsClassVII E X) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hne : S.Nonempty) :
    let _ : Nontrivial E := nontrivial_of_finrank_pos (R := ℂ) (by rw [hVII.1.dimension]; decide)
    HasPuncturedCover E X :=
  hVII.hasPuncturedCover_of_curve hb hS hne

end ClassVIICurveCoverTests

section FormDolbeaultTests

open TopologicalSpace IsManifold CategoryTheory MeasureTheory
open ANNS.ChapterIII.ComplexGeometry HolBundle.Presentation ANNSComparison

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] {n r p : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

-- For p = 0 and every q the comparison is the earlier map as a function.
example (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    (hf : HolomorphicModule.HasLocalFrames N r) (q : ℕ) (u) :
    encodedEquiv E X e _ N (framedBundle E X e N hf).data.functionEncoding
      (framedBundleIso E X e N hf) q u = dolbeaultEquiv E X e N hf q u := rfl

-- A section corresponds to its product with the constant form, form first.
open Opposite in
example {A : Atlas X} (h : A.Pure n) (E : HolBundle.Object A r) (U : Opens X)
    (s : ANNS.ChapterII.Ringed.Descent.Frame.sec E.sheaf U) (y : U) :
    (Tangent.valued h 0 E).data.predicate.ev ((Tangent.omegaWithZero h E).inv.val.app (op U) s) y =
      (Tangent.forms h 0).data.predicate.ev (omegaUnit h U) y ⊗ₜ[ℂ] E.data.predicate.ev s y :=
  omegaWithZero_inv_value h E s y

-- Reading coefficients as holomorphic forms gives the same class at p = 0.
example (N : SheafOfModules.{0} (holomorphicStructureSheaf E X))
    (hf : HolomorphicModule.HasLocalFrames N r) (q : ℕ) (u) :
    formDolbeaultEquiv E X e (functionFormCoefficients E X e N hf) q u =
      dolbeaultEquiv E X e N hf q u :=
  LinearEquiv.congr_fun (formDolbeaultEquiv_function E X e N hf q) u

variable {B : HolBundle.Object (coordinateAtlas E X e) r}
  {W : SheafOfModules.{0} (holomorphicStructureSheaf E X)}

-- Metrics exist, so the harmonic statement is not vacuous.
example (i : FormCoefficients E X e B W p) (q : ℕ) :
    ∃ (g : Fundamental.Metric (pure E X e)) (h : B.data.Metric),
      ∀ u : moduleCohomology W q, ∃! v, formHarmonicEquiv E X e g h i q v = u := by
  obtain ⟨h⟩ := B.data.metric_exists
  exact ⟨Tangent.Hermitian.choose (pure E X e), h, existsUnique_formHarmonic E X e _ h i q⟩

variable (g : Fundamental.Metric (pure E X e)) (h : B.data.Metric)

-- The definition of the Laplacian, recorded as a convention.
example (u : B.data.MixedForm ⊤) :
    Hodge.box g h ⊤ u = Hodge.anti B.data ⊤ (Hodge.antiDag g h ⊤ u) +
      Hodge.antiDag g h ⊤ (Hodge.anti B.data ⊤ u) :=
  (Hodge.formula_176 g h u).1

-- The formal adjoint has a positive sign in the integrated pairing.
example [MeasurableSpace X] [BorelSpace X] (u v : B.data.MixedForm ⊤) (hu : Hodge.Compact u) :
    Hodge.l2 g h (Hodge.antiDag g h ⊤ u) v = Hodge.l2 g h u (Hodge.anti B.data ⊤ v) :=
  Hodge.anti_formal g h u v (Or.inl hu)

-- Every form splits, in every bidegree and for every pair of metrics.
example (q : ℕ) (u : B.data.Form ⊤ p q) :
    ∃ v : Hodge.harmonic g h p q, ∃ a w,
      u = v.val + Hodge.previous B.data p q a + Hodge.dagger g h p q w :=
  Hodge.decompose g h p q u

-- In the local formula the covectors of type (0,1) multiply on the left.
open ANNS.ChapterIII.Bidegree TensorProduct in
example {F : Type} [AddCommGroup F] [Module ℂ F] (D : Fin n → Module.End ℂ F) (a : F) (v : Alg n) :
    derive .anti D (a ⊗ₜ[ℂ] v) = ∑ i, D i a ⊗ₜ[ℂ] (basisGen .anti i * v) :=
  derive_simple .anti D a v

-- The coefficient derivative of type (0,1) is half of the sum with plus i.
open ANNS.ChapterIII.Bidegree in
example {F : Type} [AddCommGroup F] [Module ℂ F]
    (R : ANNS.ChapterIII.ComplexTangent.H n → Module.End ℂ F) (i : Fin n) (a : F) :
    partialOp R .anti i a = (1/2 : ℂ) • (R (ANNS.ChapterIII.OneOne.e i) a + Complex.I • R (Complex.I • ANNS.ChapterIII.OneOne.e i) a) :=
  partialOp_apply R .anti i a

-- Line bundle coefficients in top holomorphic degree are unconditional.
example {ι : Type*} (L : LineCocycle E X ι) (q : ℕ) :
    Dolbeault.Dol (HolBundle.Presentation.Dual.bundle (bundle E X e L).data).data n q ≃ₗ[ℂ]
      moduleCohomology (L.homLine (canonicalLine E X)).moduleSheaf q :=
  formDolbeaultEquiv E X e (homCanonicalFormCoefficients E X e L) q

-- No coefficient isomorphism is supplied for scalar forms of type (n,q).
example (h : (HolBundle.Line.trivial (coordinateAtlas E X e)).data.Metric) (q : ℕ)
    (u : moduleCohomology (canonicalLine E X).moduleSheaf q) :
    ∃! v, formHarmonicEquiv E X e g h (canonicalFormCoefficients E X e) q v = u :=
  existsUnique_formHarmonic E X e g h _ q u

-- On a compact connected curve the classes of type (1,1) form a line.
example (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    [T2Space B] [CompactSpace B] [ConnectedSpace B] (c : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    finrank ℂ (Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas ℂ B c)).data 1 1) = 1 := by
  let K := canonicalLine ℂ B
  have ht : (K.homLine K).IsTrivial := LineCocycle.isTrivial_homLine_iff.mpr ⟨LineCocycle.Iso.refl K⟩
  rw [(canonicalDolbeaultEquiv ℂ B c 1).finrank_eq, ← K.finrank_hom_canonicalLine]
  exact ht.finrank_eq_one

end FormDolbeaultTests

section DeRhamPeriodTests

open Function MeasureTheory IsManifold Singular

private def lineForm : RealOneForm ℝ ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ

-- The identity curve and the form dt give plus one. This fixes the sign
-- and the factor of the integral over one edge.
example : (curveSimplex (E := ℝ) (M := ℝ) (f := id) contMDiff_id).integral
    lineForm.toRoughForm = 1 := by
  refine (integral_curveSimplex (E := ℝ) (M := ℝ) (f := id) contMDiff_id lineForm).trans ?_
  have h (t : ℝ) : lineForm.coeff id t 1 = 1 := by
    change mfderiv 𝓘(ℝ) 𝓘(ℝ) (id : ℝ → ℝ) t (1 : ℝ) = 1
    rw [mfderiv_id]
    rfl
  simp only [h]
  simp

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [SigmaCompactSpace M]

-- Every additive function on integral homology is given by a closed form.
example (k : ℕ) (L : IntegralHomology M k →+ ℝ) :
    ∃ φ : closedForms 𝓘(ℝ,E) M k,
      deRhamPeriodEquiv E M k (deRhamCohomology.mk 𝓘(ℝ,E) k φ) = L := by
  obtain ⟨a,ha⟩ := (deRhamPeriodEquiv E M k).surjective L
  obtain ⟨φ,rfl⟩ := deRhamCohomology.mk_surjective 𝓘(ℝ,E) k a
  exact ⟨φ,ha⟩

-- A closed form with zero periods is exact, in every positive degree.
example (k : ℕ) (φ : closedForms 𝓘(ℝ,E) M (k + 1))
    (h : ∀ c, deRhamPeriodEquiv E M (k + 1) (deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) φ) c = 0) :
    ∃ η : SmoothForm 𝓘(ℝ,E) M ℝ k, mextDerivₗ 𝓘(ℝ,E) k η = φ.val := by
  have hz : deRhamCohomology.mk 𝓘(ℝ,E) (k + 1) φ = 0 :=
    (deRhamPeriodEquiv E M (k + 1)).injective ((AddMonoidHom.ext h).trans (map_zero _).symm)
  exact (deRhamCohomology.mk_eq_zero_iff 𝓘(ℝ,E) (k + 1) φ).mp hz

-- In degree one the general map is the earlier one after identifying the forms.
example [PathConnectedSpace M] (α : closedOneForms E M) :
    deRhamPeriodEquiv E M 1 (deRhamCohomology.mk 𝓘(ℝ,E) 1 (closedOneFormEquiv E M α)) =
      firstDeRhamEquiv E M (Submodule.Quotient.mk α) := by
  rw [← firstDeRhamFormEquiv_mk]
  exact deRhamPeriodEquiv_one _

-- A vanishing group of integral homology gives vanishing real dimension,
-- also on a noncompact manifold.
example (k : ℕ) [Subsingleton (IntegralHomology M k)] :
    Module.finrank ℝ (deRhamCohomology 𝓘(ℝ,E) M k) = 0 :=
  (finrank_deRhamCohomology E M k).trans Module.finrank_zero_of_subsingleton

-- On a closed oriented surface, integral homology in degree zero has the
-- dimension of real homology in degree two.
open CategoryTheory AlgebraicTopology in
example {F S : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace S] [ChartedSpace F S] [IsManifold 𝓘(ℝ,F) ∞ S] [T2Space S] [CompactSpace S]
    (o : TauCeti.Manifold.Orientation 𝓘(ℝ,F) S (Fin 2)) (hF : Module.finrank ℝ F = 2) :
    Module.finrank ℤ (IntegralHomology S 0) =
      Module.finrank ℝ (((singularHomologyFunctor (ModuleCat.{0} ℝ) 2).obj (ModuleCat.of ℝ ℝ)).obj
        (TopCat.of S)) :=
  finrank_integralHomology_eq_finrank_realHomology (n := 1) o hF (p := 0) (q := 2) rfl

end DeRhamPeriodTests

section HolomorphicFormTests

open CategoryTheory TopologicalSpace IsManifold HolomorphicForm

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {U : Opens X}

-- The three comparisons keep values. In top degree the value is taken on the basis.
example (g : HolomorphicFunction E U) (y : U) (v : Fin 0 → E) :
    (zeroSectionsEquiv U g).val y v = g y := rfl

example (s : HolomorphicDeRham.sections E U) (y : U) (v : Fin 1 → E) :
    (oneSectionsEquiv U s).val y v = s.val y (v 0) := rfl

example [FiniteDimensional ℂ E] {n : ℕ} (e : Basis (Fin n) ℂ E)
    (s : HolomorphicForm.sections E n U) (y : U) :
    (topSectionsEquiv e U s).val y = s.val y e := rfl

-- The terms of the holomorphic de Rham sequence on a surface are forms of degree one and two.
example [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E) :
    Nonempty (HolomorphicDeRham.cotangent E X ≅ HolomorphicForm.moduleSheaf E X 1) ∧
      Nonempty (HolomorphicForm.moduleSheaf E X 2 ≅ (canonicalLine E X).moduleSheaf) :=
  ⟨⟨oneIso E X⟩,⟨topIso X e⟩⟩

-- The coordinate differential of that sequence is the exterior derivative
-- evaluated on the basis, with the same sign.
example (e : Basis (Fin 2) ℂ E) {α : E → E →L[ℂ] ℂ} {x : E} (h : DifferentiableAt ℂ α x) :
    HolomorphicDeRham.exterior e α x = extDeriv (fun y ↦ covectorEquiv E (α y)) x e :=
  (extDeriv_covector e h).symm

end HolomorphicFormTests

section ScalarDolbeaultTests

open CategoryTheory TopologicalSpace IsManifold exteriorPower
open ANNS.ChapterIII.ComplexGeometry HolBundle.Presentation ANNSComparison

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

-- A product of two covectors has the usual determinant, with coefficient one.
example (f : Fin 2 → Dual ℂ (Fin n → ℂ)) (v : Fin 2 → E) :
    formModelEquiv E e 2 (ιMulti ℂ 2 f) v =
      f 0 (e (v 0)) * f 1 (e (v 1)) - f 1 (e (v 0)) * f 0 (e (v 1)) := by
  rw [formModelEquiv_ιMulti,Matrix.det_fin_two]
  rfl

variable [FiniteDimensional ℂ E]
  (X : Type) [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]
  [T2Space X] [CompactSpace X] (p q : ℕ)

-- The sheaf isomorphism has the prescribed values on tangent vectors.
open Opposite in
example (U : Opens X) (s : HolomorphicForm.sections E p U) (y : U) (v : Fin p → E) :
    pairingDual ℂ (Fin n → ℂ) p ((Tangent.forms (pure E X e) p).data.predicate.ev
      ((omegaIso E X e p).inv.val.app (op U) s) y) (ιMulti ℂ p (e ∘ v)) = s.val y v :=
  (formModelEquiv_apply e _ v).symm.trans (DFunLike.congr_fun (omegaIso_inv_app E X e p U s y) v)

-- No coefficient isomorphism is supplied, for any p and q.
example : Nonempty (Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E X e)).data p q ≃ₗ[ℂ]
    moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) :=
  ⟨scalarDolbeaultEquiv E X e p q⟩

-- The cohomology of holomorphic forms vanishes in excess degree on either side.
example (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton (moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) :=
  subsingleton_holomorphicForm_cohomology E X h

-- Doubling the basis vector doubles the evaluation, so the determinant is that
-- of the new basis in the old one.
example (b b' : Basis (Fin 1) ℂ E) (h : b' 0 = (2 : ℂ) • b 0) (α : E [⋀^Fin 1]→L[ℂ] ℂ) :
    HolomorphicForm.topEquiv b' α = 2 * HolomorphicForm.topEquiv b α := by
  rw [HolomorphicForm.topEquiv_change b b',Basis.det_apply,Matrix.det_fin_one,
    Basis.toMatrix_apply,h]
  simp

-- Every class has one harmonic representative for each pair of metrics.
example (g : Fundamental.Metric (pure E X e))
    (h : (HolBundle.Line.trivial (coordinateAtlas E X e)).data.Metric)
    (u : moduleCohomology (HolomorphicForm.moduleSheaf E X p) q) :
    ∃! v : Hodge.harmonic g h p q,
      scalarDolbeaultEquiv E X e p q (Hodge.harmonicToClass g h p q v) = u :=
  by
    let gm : HermitianMetric E X := Classical.choice (HermitianMetric.nonempty (E := E) (M := X))
    let w := (gm.harmonicDolbeaultEquiv p q).symm u
    refine ⟨gm.scalarHarmonicCoordinatesEquiv e g h p q w, ?_, ?_⟩
    · change scalarDolbeaultEquiv E X e p q
        (Hodge.harmonicToClass g h p q (gm.scalarHarmonicCoordinatesEquiv e g h p q w)) = u
      rw [gm.scalarHarmonicCoordinatesEquiv_apply, ← gm.harmonicDolbeaultEquiv_apply]
      exact (gm.harmonicDolbeaultEquiv p q).apply_symm_apply u
    · intro v hv
      apply (formHarmonicEquiv E X e g h (scalarFormCoefficients E X e p) q).injective
      change scalarDolbeaultEquiv E X e p q (Hodge.harmonicToClass g h p q v) =
        scalarDolbeaultEquiv E X e p q
          (Hodge.harmonicToClass g h p q (gm.scalarHarmonicCoordinatesEquiv e g h p q w))
      rw [hv, gm.scalarHarmonicCoordinatesEquiv_apply, ← gm.harmonicDolbeaultEquiv_apply]
      exact ((gm.harmonicDolbeaultEquiv p q).apply_symm_apply u).symm

-- The coefficients at p = 0 are the functions themselves.
open Opposite in
example (U : Opens X) (f : HolomorphicFunction E U) (y : U) :
    (show Fin 1 → ℂ from (HolBundle.Line.trivial (coordinateAtlas E X e)).data.predicate.ev
      ((functionLineIso E X e).hom.val.app (op U) f) y) 0 = f y :=
  functionLineIso_value E X e U f y 0

-- At p = 0 the comparison is the one by functions on the trivial line.
example (v : Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E X e)).data 0 q) :
    scalarDolbeaultEquiv E X e 0 q v = moduleCohomologyMap q (HolomorphicForm.zeroIso E X).hom
      (encodedEquiv E X e _ (SheafOfModules.unit (holomorphicStructureSheaf E X))
        (HolBundle.Line.trivial (coordinateAtlas E X e)).data.functionEncoding
        (functionLineIso E X e) q v) :=
  scalarDolbeaultEquiv_zero E X e q v

-- In top degree the comparison is the canonical one, on the basis of e.
example (v : Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E X e)).data n q) :
    moduleCohomologyMap q (HolomorphicForm.topIso X (coordinateBasis e)).hom
      (scalarDolbeaultEquiv E X e n q v) = canonicalDolbeaultEquiv E X e q v :=
  scalarDolbeaultEquiv_top E X e q v

end ScalarDolbeaultTests

section ComplexDeRhamTests

open TauCeti IsManifold

variable {E F X Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Y] [ChartedSpace F Y] [IsManifold 𝓘(ℝ,F) ∞ Y] [T2Space Y] [SigmaCompactSpace Y]
  (k : ℕ)

-- The real part of a complex period is the real period of the real part.
example (φ : complexClosedForms E X k) (c : IntegralHomology X k) :
    (complexDeRhamPeriodEquiv E X k (Submodule.Quotient.mk φ) c).re =
      deRhamPeriodEquiv E X k (deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.reCLM φ)) c := by
  rw [complexDeRhamPeriodEquiv_apply,complexDeRhamParts_mk]
  simp

-- The imaginary part comes from the second component.
example (φ : complexClosedForms E X k) (c : IntegralHomology X k) :
    (complexDeRhamPeriodEquiv E X k (Submodule.Quotient.mk φ) c).im =
      deRhamPeriodEquiv E X k (deRhamCohomology.mk 𝓘(ℝ,E) k (complexClosedCoeff Complex.imCLM φ)) c := by
  rw [complexDeRhamPeriodEquiv_apply,complexDeRhamParts_mk]
  simp

-- All complex values on integral homology occur, without compactness.
example (f : IntegralHomology X k →+ ℂ) :
    ∃! a : ComplexDeRham E X k, complexDeRhamPeriodEquiv E X k a = f :=
  (complexDeRhamPeriodEquiv E X k).bijective.existsUnique f

-- Periods of a pullback are evaluated on the image class.
example {f : Y → X} (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f) (a : deRhamCohomology 𝓘(ℝ,E) X k)
    (c : IntegralHomology Y k) :
    deRhamPeriodEquiv F Y k (deRhamCohomology.map f hf k a) c =
      deRhamPeriodEquiv E X k a (IntegralHomology.map ⟨f,hf.continuous⟩ k c) :=
  deRhamPeriodEquiv_pullback hf k a c

end ComplexDeRhamTests

section HolomorphicComplexTests

open CategoryTheory TopologicalSpace IsManifold HolomorphicForm

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] (p : ℕ)

example : derivativeMap E X p ≫ derivativeMap E X (p + 1) = 0 := derivativeMap_comp E X p

example : (holomorphicDeRhamComplex E X).d p (p + 1) = derivativeMap E X p :=
  holomorphicDeRhamComplex_d E X p

-- The surface sequence is the general one, with coefficient one.
example [FiniteDimensional ℂ E] (e : Basis (Fin 2) ℂ E) :
    additiveSheafMap (zeroIso E X).hom ≫ derivativeMap E X 0 =
        HolomorphicDeRham.d₀ E X ≫ additiveSheafMap (oneIso E X).hom ∧
      additiveSheafMap (oneIso E X).hom ≫ derivativeMap E X 1 ≫ additiveSheafMap (topIso X e).hom =
        HolomorphicDeRham.d₁ X e :=
  ⟨zeroIso_derivativeMap E X,oneIso_derivativeMap_topIso X e⟩

end HolomorphicComplexTests

section ModuleTensorTests

open CategoryTheory TopologicalSpace IsManifold HolomorphicModule HolomorphicForm

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {N N' : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U V : Opens X} (p : ℕ)

-- Functions move between the two factors.
example (g : HolomorphicFunction E U) (w : sections E p U) (b : onOpen N U) :
    formTensor (g • w) b = formTensor w (g • b) :=
  (smul_formTensor g w b).trans (formTensor_smul g w b).symm

-- A frame with two sections gives unique coefficients in the forms.
example {s : Fin 2 → onOpen N U} (hs : IsFreeTuple s) (h : V ≤ U)
    (t : onOpen (coefficientSheaf p N) V) :
    ∃! w : Fin 2 → sections E p V,
      formTensor (w 0) (HolomorphicModule.restrict N h (s 0)) +
        formTensor (w 1) (HolomorphicModule.restrict N h (s 1)) = t := by
  simpa only [coefficientFrameEquiv_apply,Fin.sum_univ_two] using
    (coefficientFrameEquiv p hs h).bijective.existsUnique t

-- Over an empty frame the coefficients vanish, and so does the product.
example {s : Fin 0 → onOpen N U} (hs : IsFreeTuple s) (t : onOpen (coefficientSheaf p N) U) :
    t = 0 := by
  obtain ⟨w,rfl⟩ := (coefficientFrameEquiv p hs le_rfl).surjective t
  rw [coefficientFrameEquiv_apply,Fin.sum_univ_zero]

-- The symmetry exchanges the factors, and the units multiply by a function.
open Opposite in
example (a : onOpen N U) (b : onOpen N' U) (g : HolomorphicFunction E U) :
    (moduleTensorComm N N').hom.val.app (op U) (sectionTensor a b) = sectionTensor b a ∧
      (moduleTensorUnit N).hom.val.app (op U) (sectionTensor a (functionSection g)) = g • a ∧
        (coefficientZeroIso N).hom.val.app (op U) (formTensor (zeroSectionsEquiv U g) a) = g • a :=
  ⟨moduleTensorComm_sectionTensor a b,moduleTensorUnit_sectionTensor a g,
    coefficientZeroIso_formTensor N g a⟩

example (f : N ⟶ N') (g : N' ⟶ N) (h : f ≫ g = 𝟙 N) :
    coefficientMap p f ≫ coefficientMap p g = 𝟙 _ := by
  rw [← coefficientMap_comp,h,coefficientMap_id]

end ModuleTensorTests

section BundleFormTests

open CategoryTheory TopologicalSpace IsManifold Opposite HolomorphicModule HolomorphicForm
open ANNS.ChapterIII.ComplexGeometry HolBundle.Presentation ANNSComparison

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) {ι κ : Type*} (L : LineCocycle E X ι) (K : LineCocycle E X κ)
  {U : Opens X}

-- The tensor product of line bundles multiplies sections, first factor first.
example (s : L.sectionsOn U) (t : K.sectionsOn U) (x : U) :
    (show (L.tensor K).sectionsOn U from (L.tensorModuleIso K).hom.val.app (op U)
      (sectionTensor (A := L.moduleSheaf) (B := K.moduleSheaf) s t)).val x = s.val x * t.val x :=
  congrArg (fun a : (L.tensor K).sectionsOn U ↦ a.val x) (L.tensorModuleIso_sectionTensor K s t)

-- A top form times a section of L is a section of K ⊗ L.
example (b : Basis (Fin n) ℂ E) (w : sections E n U) (s : L.sectionsOn U) (x : U) :
    (show ((canonicalLine E X).tensor L).sectionsOn U from
      (coefficientLineIso b L).hom.val.app (op U) (formTensor (N := L.moduleSheaf) w s)).val x =
        w.val x b * s.val x :=
  coefficientLineIso_formTensor b L w s x

variable [T2Space X] [CompactSpace X] (p q : ℕ)
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) {r : ℕ} (hf : HasLocalFrames N r)

-- No isomorphism of coefficients is supplied, for bundles and all p and q.
example : Nonempty (Dolbeault.Dol (framedBundle E X e N hf).data p q ≃ₗ[ℂ]
    moduleCohomology (coefficientSheaf p N) q) :=
  ⟨bundleDolbeaultEquiv E X e p N hf q⟩

-- The coefficient of a product w ⊗ b is the product of the values.
open scoped TensorProduct in
example (w : sections E p U) (b : onOpen N U) (y : U) :
    (Tangent.valued (pure E X e) p (framedBundle E X e N hf)).data.predicate.ev
      ((bundleFormCoefficients E X e p N hf).hom.val.app (op U) (formTensor w b)) y =
    (Tangent.forms (pure E X e) p).data.predicate.ev ((omegaIso E X e p).inv.val.app (op U) w) y
      ⊗ₜ[ℂ] (framedBundle E X e N hf).data.predicate.ev
        ((framedBundleIso E X e N hf).hom.val.app (op U) b) y :=
  bundleFormCoefficients_formTensor E X e p N hf U w b y

-- A line bundle supplies its own frames. In top degree the coefficients are K ⊗ L.
example (b : Basis (Fin n) ℂ E) :
    Nonempty (Dolbeault.Dol (framedBundle E X e L.moduleSheaf L.hasLocalFrames).data n q ≃ₗ[ℂ]
      ((canonicalLine E X).tensor L).cohomology q) :=
  ⟨(bundleDolbeaultEquiv E X e n L.moduleSheaf L.hasLocalFrames q).trans
    (moduleCohomologyEquiv q (coefficientLineIso b L))⟩

-- Each class has one harmonic representative.
example (g : Fundamental.Metric (pure E X e)) (h : (framedBundle E X e N hf).data.Metric)
    (u : moduleCohomology (coefficientSheaf p N) q) :
    ∃! v : Hodge.harmonic g h p q,
      bundleDolbeaultEquiv E X e p N hf q (Hodge.harmonicToClass g h p q v) = u :=
  by
    let g₀ : HermitianMetric E X := Classical.choice HermitianMetric.nonempty
    let h₀ : BundleMetric E X N hf :=
      Classical.choice (BundleMetric.nonempty E X N hf)
    let f := g₀.bundleHarmonicCoordinatesEquiv hf h₀ hf e g h p q
    let w := (g₀.bundleHarmonicEquiv hf h₀ p q).symm u
    refine ⟨f w, ?_, ?_⟩
    · dsimp only [f, w]
      rw [g₀.bundleHarmonicCoordinatesEquiv_apply, LinearEquiv.apply_symm_apply]
    · intro v hv
      apply f.symm.injective
      apply (g₀.bundleHarmonicEquiv hf h₀ p q).injective
      rw [LinearEquiv.symm_apply_apply]
      rw [← g₀.bundleHarmonicCoordinatesEquiv_apply hf h₀ hf e g h p q (f.symm v)]
      rw [LinearEquiv.apply_symm_apply, hv, LinearEquiv.apply_symm_apply]

-- At p = 0 it is the earlier comparison.
example (v : Dolbeault.Dol (framedBundle E X e N hf).data 0 q) :
    moduleCohomologyMap q (coefficientZeroIso N).hom (bundleDolbeaultEquiv E X e 0 N hf q v) =
      dolbeaultEquiv E X e N hf q v :=
  bundleDolbeaultEquiv_zero E X e N hf q v

include hf in
example (h : finrank ℂ E < p ∨ finrank ℂ E < q) :
    Subsingleton (moduleCohomology (coefficientSheaf p N) q) :=
  subsingleton_coefficientSheaf_cohomology E X hf h

end BundleFormTests

section ModuleHomTests

open CategoryTheory TopologicalSpace IsManifold Opposite HolomorphicModule

variable {E : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]
  {N P : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {U : Opens X}

-- The product p ⊗ u sends a section a to u(a) p.
example (p : onOpen P U) (u : onOpen (moduleDual N) U) (a : onOpen N U) :
    (moduleHomEval N P).val.app (op U)
      (sectionTensor a ((tensorDualToHom N P).val.app (op U) (sectionTensor p u))) =
        dualAt u le_rfl a • p := by
  rw [tensorDualToHom_sectionTensor]
  refine (moduleHomEval_sectionTensor a (rankOneHom p u)).trans ?_
  rw [homAt_rankOneHom,restrict_self]

-- The form with index zero reads the first coefficient, not the second.
example {s : Fin 2 → onOpen N U} (hs : IsFreeTuple s) (f g : HolomorphicFunction E U) :
    dualAt (dualFrame hs 0) le_rfl (f • s 0 + g • s 1) = f := by
  rw [dualAt_dualFrame]
  have h := hs.coeff_sum le_rfl ![f,g]
  rw [Fin.sum_univ_two,restrict_self,restrict_self] at h
  exact congrFun h 0

end ModuleHomTests

section BundleDualityTests

open TopologicalSpace IsManifold HolomorphicModule SerreDuality

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

-- Dimensions in complementary degrees, for a bundle of any rank.
example (hf : HasLocalFrames N r) (h : finrank ℂ E = 3) :
    finrank ℂ (moduleCohomology N 1) =
      finrank ℂ (moduleCohomology (moduleTensor (canonicalLine E X).moduleSheaf (moduleDual N)) 2) :=
  finrank_serreDuality E X hf h.symm

-- The dual of a bundle of rank r is a bundle of rank r.
example (hf : HasLocalFrames N r) : HasLocalFrames (moduleDual N) r := hf.moduleDual

-- For lines the general duality is the earlier one, with constant one.
example {ι : Type*} (L : LineCocycle E X ι) {n q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (h : q + l = n)
    (x : L.cohomology q) (y : moduleCohomology (dualCoefficients E X L.moduleSheaf) l) :
    serreDualityEquiv E X e L.moduleSheaf L.hasLocalFrames h x y =
      L.serreCohomologyEquiv e h x (moduleCohomologyEquiv l (dualLineIso E X L) y) :=
  serreDualityEquiv_line E X e L h x y

end BundleDualityTests

section DualityPairingTests

open TopologicalSpace IsManifold HolomorphicModule SerreDuality

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r n q l : ℕ}

-- A class which pairs to zero with every class of the complementary degree is zero.
example (e : E ≃L[ℂ] (Fin n → ℂ)) (hf : HasLocalFrames N r) (h : q + l = n)
    (x : moduleCohomology N q) (hx : ∀ y, serrePairing E X e N hf h x y = 0) : x = 0 :=
  (isPerfPair_serrePairing E X e N hf h).bijective_left.injective
    (LinearMap.ext fun y ↦ (hx y).trans (by simp))

-- The same in the other variable.
example (e : E ≃L[ℂ] (Fin n → ℂ)) (hf : HasLocalFrames N r) (h : q + l = n)
    (y : moduleCohomology (dualCoefficients E X N) l)
    (hy : ∀ x, serrePairing E X e N hf h x y = 0) : y = 0 :=
  (isPerfPair_serrePairing E X e N hf h).bijective_right.injective
    (LinearMap.ext fun x ↦ (hy x).trans (by simp))

end DualityPairingTests

section SphereResidueTests

open RiemannSphere LineCocycle

-- The trace takes every value on multiples of the logarithmic class.
example (a : ℂ) : serreTrace RiemannSphere (a • sphereLogClass) = a := by
  rw [map_smul,serreTrace_sphereLogClass,smul_eq_mul,mul_one]

-- A concrete cutoff satisfies the hypotheses, and the integral is `2πi`.
example : (∫ z : ℂ, (-2 * Complex.I) *
    Complex.ofReal (deriv (fun t ↦ Real.smoothTransition (2 - 3 * t)) (‖z‖ ^ 2))) =
      2 * Complex.ofReal Real.pi * Complex.I := by
  have h := sphere_integral_eq_residue_trace (fun t ↦ Real.smoothTransition (2 - 3 * t))
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
    (by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)] with t ht
      rw [Set.mem_Iio] at ht
      exact Real.smoothTransition.one_of_one_le (by linarith))
    (fun t ht ↦ Real.smoothTransition.zero_of_nonpos (by linarith)) 1
  simpa only [one_smul,serreTrace_sphereLogClass,mul_one] using h

-- The logarithmic class is a nonzero class.
example : sphereLogClass ≠ 0 := by
  intro h
  have := serreTrace_sphereLogClass
  rw [h,map_zero] at this
  exact zero_ne_one this

end SphereResidueTests

section DualityTraceTests

open TopologicalSpace IsManifold HolomorphicModule SerreDuality ANNSComparison
open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r n q l : ℕ}

-- The trace is not zero as soon as some bundle has a nonzero class.
example (e : E ≃L[ℂ] (Fin n → ℂ)) (hf : HasLocalFrames N r) (h : q + l = n)
    (x : moduleCohomology N q) (hx : x ≠ 0) : canonicalTrace E X e ≠ 0 := by
  intro ht
  apply hx
  apply (isPerfPair_serrePairing E X e N hf h).bijective_left.injective
  rw [map_zero]
  ext y
  obtain ⟨v',rfl⟩ := (dolbeaultEquiv E X e N hf q).surjective x
  obtain ⟨w',rfl⟩ := (dualDolbeaultEquiv E X e N hf l).surjective y
  obtain ⟨v,rfl⟩ := Submodule.Quotient.mk_surjective _ v'
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective _ w'
  refine (serrePairing_eq_trace E X e N hf h v w).trans ?_
  rw [ht]
  rfl

end DualityTraceTests

section ModuleExtTests

open TopologicalSpace IsManifold HolomorphicModule CategoryTheory CategoryTheory.Limits
open CategoryTheory.Abelian

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r q : ℕ}

-- The tensor product with a bundle keeps monomorphisms of arbitrary modules.
example (hf : HasLocalFrames A r) (f : B ⟶ C) [Mono f] : Mono (moduleTensorMap (𝟙 A) f) := by
  have := hf.preservesFiniteLimits_moduleTensorLeft
  exact inferInstanceAs (Mono ((moduleTensorLeft A).map f))

-- Ranks multiply, so the tangent sheaf twisted by a bundle of rank `r` has rank `r dim X`.
example (hA : HasLocalFrames A r) (hB : HasLocalFrames B q) :
    HasLocalFrames (moduleTensor A B) (r * q) := hA.moduleTensor hB
example [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ X] (hA : HasLocalFrames A r) :
    HasLocalFrames (moduleTensor (tangentSheaf E X) A) (Module.finrank ℂ E * r) :=
  (hasLocalFrames_tangentSheaf E X).moduleTensor hA

-- It acts additively on extensions, and keeps compositions.
example (hf : HasLocalFrames A r) {D : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    {m n : ℕ} (h : q + m = n) (y y' : moduleExt B C q) (z : moduleExt C D m) :
    haveI := hf.isTensorExact
    extTensorLeft A ((y + y').comp z h) =
      (extTensorLeft A y).comp (extTensorLeft A z) h +
        (extTensorLeft A y').comp (extTensorLeft A z) h := by
  have := hf.isTensorExact
  rw [extTensorLeft_comp,map_add,Ext.add_comp]

-- An extension of the structure sheaf is zero when its cohomology class is zero.
example (y : moduleExt (unitModule E X) B q) (h : extToCohomology y = 0) : y = 0 :=
  (moduleExtEquiv B q).injective (h.trans (map_zero (moduleExtEquiv B q)).symm)

end ModuleExtTests

section ModuleCupTests

open TopologicalSpace IsManifold HolomorphicModule

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace X]
  [ChartedSpace E X] {A B C : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r p q n : ℕ}

-- A bundle may be the first factor, with arbitrary coefficients in the second. In
-- degree zero the product is a ⊗ b, with the section of the bundle on the left.
example (hf : HasLocalFrames A r) (a : onOpen A (⊤ : Opens X)) (b : onOpen B (⊤ : Opens X)) :
    haveI := hf.isTensorExact
    moduleCohomologyZero (moduleTensor A B) (moduleCup (add_zero 0)
      ((moduleCohomologyZero A).symm a) ((moduleCohomologyZero B).symm b)) = sectionTensor a b := by
  have := hf.isTensorExact
  exact (moduleCup_zero _ _).trans (congrArg₂ sectionTensor
    ((moduleCohomologyZero A).apply_symm_apply a) ((moduleCohomologyZero B).apply_symm_apply b))

-- Multiplication by the constant one loses nothing.
example [IsTensorExact A] (x : moduleCohomology A p)
    (h : moduleCup (add_zero p) x (moduleCohomologyOne E X) = 0) : x = 0 := by
  rw [← moduleCup_one_right x,h,map_zero]

-- For `x` of degree one the connecting map of the second factor changes the sign.
-- The connecting map of the first factor does not, for `y` of degree one.
example {S : CategoryTheory.ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
    [IsTensorExact A] (hS : S.ShortExact) (x : moduleCohomology A 1) (y : moduleCohomology S.X₃ 0) :
    moduleCup (n := 2) rfl x (moduleCohomologyδ hS 0 y) =
      -moduleCohomologyδ (hS.map_of_exact (moduleTensorLeft A)) 1 (moduleCup (n := 1) rfl x y) := by
  refine (moduleCup_δ_right hS (n := 1) rfl x y).trans ?_
  rw [pow_one,neg_one_smul]

example {S : CategoryTheory.ShortComplex (SheafOfModules.{0} (holomorphicStructureSheaf E X))}
    [IsTensorExact S.X₁] [IsTensorExact S.X₂] [IsTensorExact S.X₃] (hS : S.ShortExact)
    (x : moduleCohomology S.X₃ 0) (y : moduleCohomology B 1) :
    moduleCup (n := 2) rfl (moduleCohomologyδ hS 0 x) y =
      moduleCohomologyδ (shortExact_moduleTensorRight hS B) 1 (moduleCup (n := 1) rfl x y) :=
  moduleCup_δ_left hS (n := 1) rfl x y

-- With a global section on the right the product is induced by a map of modules.
example (hf : HasLocalFrames A r) (b : onOpen B (⊤ : Opens X)) (x : moduleCohomology A p)
    (hx : moduleCohomologyMap p (tensorSectionRight A b) x ≠ 0) :
    haveI := hf.isTensorExact
    moduleCup (add_zero p) x ((moduleCohomologyZero B).symm b) ≠ 0 := by
  have := hf.isTensorExact
  rw [moduleCup_zero_right]
  exact fun h ↦ hx ((congrArg (fun c ↦ moduleCohomologyMap p (tensorSectionRight A c) x)
    ((moduleCohomologyZero B).apply_symm_apply b)).symm.trans h)

-- A triple product may be computed from either side.
example [IsTensorExact A] [IsTensorExact B] (x : moduleCohomology A 1) (y : moduleCohomology B 1)
    (z : moduleCohomology C 1) (h : moduleCup (n := 2) rfl y z = 0) :
    moduleCup (n := 3) rfl (moduleCup (n := 2) rfl x y) z = 0 := by
  apply (moduleCohomologyEquiv 3 (moduleTensorAssoc A B C)).injective
  refine (moduleCup_assoc rfl rfl rfl rfl x y z).trans ?_
  rw [h,map_zero,map_zero]

end ModuleCupTests

section FormSheafTests

open TopologicalSpace ANNSComparison ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry
open HolBundle HolBundle.Presentation

variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r p q : ℕ}
  {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) V)]
  {P : Presentation A V r} {U : Opens X}

-- A holomorphic multiple of a closed form is closed.
example (f : A.Ring U) (v : P.Form U p q) (hv : P.dbar U p q v = 0) :
    P.dbar U p q (f • v) = 0 := by
  rw [FormSheaf.dbar_smul,hv,smul_zero]

-- A closed form of type (p,q+1) is locally in the image of the Dolbeault operator.
example : CategoryTheory.Epi (FormSheaf.dbarClosed P p q) :=
  (FormSheaf.closedSequence_shortExact P p q).epi_g

-- For any acyclic resolution the comparison has the sign minus one in degree one.
open CategoryTheory CategoryTheory.Limits ANNS.ChapterII.ResolutionCycles in
example {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] [EnoughInjectives C]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] {K : CochainComplex C ℕ} {A : C}
    {a : A ⟶ K.X 0} (h : ANNS.ChapterII.IsAcyclicResolution F K a) :
    ResolutionBoundary.iterate F h.exact 1 0 1 rfl ≫
      (F.rightDerived 1).map (h.augmentation F).inv ≫
        (ANNS.ChapterII.ResolutionSign.canonical F h 1).hom =
          -((cyclesComparison F K 1).hom ≫ (applied F K).homologyπ 1) :=
  (ResolutionBoundary.iterate_canonical F h 1).trans (neg_one_zsmul _)

-- The product of closed forms is closed.
example {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)] {Q : Presentation A W r}
    (B : Partners P Q) {i j k : ℕ} (v : P.Form U 0 i) (w : Q.Form U k j)
    (hv : P.dbar U 0 i v = 0) (hw : Q.dbar U k j w = 0) :
    (ScalarForm.trivialLine A).dbar U k (i + j) (FormSheaf.wedge B v w rfl) = 0 :=
  FormSheaf.dbar_wedge_eq_zero B v w hv hw rfl

-- For `v` of type `(0,1)` the operator passes `v` with the sign `-1`.
example {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module ℂ (W x)]
    [TopologicalSpace (Bundle.TotalSpace (ComplexTangent.H r) W)] {Q : Presentation A W r}
    (B : Partners P Q) {j k : ℕ} (v : P.Form U 0 1) (w : Q.Form U k j)
    (hv : P.dbar U 0 1 v = 0) :
    (ScalarForm.trivialLine A).dbar U k (1 + j) (FormSheaf.wedge B v w rfl) =
      -FormSheaf.wedge B v (Q.dbar U k j w) rfl := by
  rw [FormSheaf.dbar_wedge,hv,FormSheaf.wedge_zero_left,pow_one,zero_add]
  exact neg_one_smul ℂ (FormSheaf.wedge B v (Q.dbar U k j w) rfl)

-- For `q = l = 1` the signs of the two comparisons and of the product cancel.
example : ANNS.ChapterII.ResolutionSign.sign 2 = -1 ∧
    ANNS.ChapterII.ResolutionSign.sign 1 * ANNS.ChapterII.ResolutionSign.sign 1 = 1 := by
  have h := FormSheaf.sign_add 1 1
  rw [ANNS.ChapterII.ResolutionSign.sign_sq] at h
  exact ⟨by simpa using h,ANNS.ChapterII.ResolutionSign.sign_sq 1⟩

end FormSheafTests

section SerreCupTests

open TopologicalSpace IsManifold HolomorphicModule SerreDuality

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}

-- Two classes of degree one on a surface. The formula has no sign.
example (e : E ≃L[ℂ] (Fin 2 → ℂ)) (hf : HasLocalFrames N r) (x : moduleCohomology N 1)
    (y : moduleCohomology (dualCoefficients E X N) 1) :
    haveI := hf.isTensorExact
    serrePairing E X e N hf rfl x y = canonicalTrace E X e
      (moduleCohomologyMap 2 (dualEvaluation N (canonicalLine E X).moduleSheaf)
        (moduleCup rfl x y)) := by
  have := hf.isTensorExact
  exact serrePairing_eq_cup E X e N hf rfl x y

-- On a curve a class of degree one is paired with a section `y` by the map that
-- `a ↦ a ⊗ y`, followed by the evaluation, induces in degree one.
example (e : E ≃L[ℂ] (Fin 1 → ℂ)) (hf : HasLocalFrames N r) (x : moduleCohomology N 1)
    (y : moduleCohomology (dualCoefficients E X N) 0) :
    serrePairing E X e N hf (add_zero 1) x y = canonicalTrace E X e
      (moduleCohomologyMap 1 (dualEvaluation N (canonicalLine E X).moduleSheaf)
        (moduleCohomologyMap 1
          (tensorSectionRight N (moduleCohomologyZero (dualCoefficients E X N) y)) x)) := by
  have := hf.isTensorExact
  rw [serrePairing_eq_cup,moduleCup_zero_right]

-- On a curve the pairing agrees with the isomorphism when the class of `N` has degree
-- zero, and is its negative when it has degree one.
example (e : E ≃L[ℂ] (Fin 1 → ℂ)) (hf : HasLocalFrames N r) (x : moduleCohomology N 0)
    (y : moduleCohomology (dualCoefficients E X N) 1) :
    serrePairing E X e N hf (zero_add 1) x y = serreDualityEquiv E X e N hf (zero_add 1) x y := by
  rw [serrePairing_apply,pow_zero,one_mul]

example (e : E ≃L[ℂ] (Fin 1 → ℂ)) (hf : HasLocalFrames N r) (x : moduleCohomology N 1)
    (y : moduleCohomology (dualCoefficients E X N) 0) :
    serrePairing E X e N hf (add_zero 1) x y = -serreDualityEquiv E X e N hf (add_zero 1) x y := by
  rw [serrePairing_apply,pow_one,neg_one_mul]

set_option maxRecDepth 4000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- For forms of type `(0,1)` and `(1,0)` on a curve the isomorphism is the negative of
-- the integral of `v ∧ w`.
example (e : E ≃L[ℂ] (Fin 1 → ℂ)) (hf : HasLocalFrames N r)
    (g : ANNS.ChapterIII.ComplexGeometry.Fundamental.Metric (ANNSComparison.pure E X e))
    (v : closedDolbeaultForms (ANNSComparison.framedBundle E X e N hf).data 0 1)
    (w : closedDolbeaultForms
      (ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Dual.bundle
        (ANNSComparison.framedBundle E X e N hf).data).data 1 0) :
    let := borel X
    let : BorelSpace X := ⟨rfl⟩
    serreDualityEquiv E X e N hf (add_zero 1)
      (ANNSComparison.dolbeaultEquiv E X e N hf 1 (dolbeaultClass v))
      (dualDolbeaultEquiv E X e N hf 0 (dolbeaultClass w)) =
        -(ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Partners.evaluation
          (ANNSComparison.framedBundle E X e N hf).data).flip.integrate g v.val w.val := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  have h := serrePairing_integral E X e N hf g (add_zero 1) v w
  have hs := serrePairing_apply E X e N hf (add_zero 1)
    (ANNSComparison.dolbeaultEquiv E X e N hf 1 (dolbeaultClass v))
    (dualDolbeaultEquiv E X e N hf 0 (dolbeaultClass w))
  rw [pow_one,neg_one_mul] at hs
  exact neg_eq_iff_eq_neg.mp (hs.symm.trans h)

end SerreCupTests

section CechConnectingTests

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TauCeti.Topology CechComparison

variable {X : TopCat.{0}} [CompactSpace X] [NormalSpace X]

-- A section with zero Čech connecting class has zero connecting class.
example {S : ShortComplex (X.Sheaf (ModuleCat.{0} ℂ))} (hS : S.ShortExact)
    (hS' : (S.map forgetSheaf).ShortExact) (s : S.X₃.obj.obj (op ⊤))
    (h : hS.cechCohomologyδ 0 (cechZero S.X₃ s) = 0) :
    Sheaf.H.δ hS' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) = 0 := by
  rw [← comparison_δ hS hS' s,h,map_zero]

-- The comparison carries a connecting class to the connecting class, not to its negative.
example {S : ShortComplex (X.Sheaf (ModuleCat.{0} ℂ))} (hS : S.ShortExact)
    (hS' : (S.map forgetSheaf).ShortExact) (s : S.X₃.obj.obj (op ⊤))
    (h : comparison 1 S.X₁ (hS.cechCohomologyδ 0 (cechZero S.X₃ s)) =
      -Sheaf.H.δ hS' 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s)) :
    (2 : ℤ) • Sheaf.H.δ hS' 0 1 rfl
      ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) = 0 := by
  rw [comparison_δ hS hS' s] at h
  rw [two_zsmul]
  exact eq_neg_iff_add_eq_zero.mp h

-- If the lifts of two sections of one sheaf have the same differences, then the two
-- connecting classes agree.
example {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hT : T.ShortExact) {ι : Type} (U : ι → Opens X) (hU : iSup U = ⊤)
    (s s' : T.X₃.obj.obj (op ⊤)) (b b' : ∀ i, T.X₂.obj.obj (op (U i)))
    (hb : ∀ i, T.g.hom.app (op (U i)) (b i) = ANNS.ChapterII.OrderedCech.res T.X₃.obj le_top s)
    (hb' : ∀ i, T.g.hom.app (op (U i)) (b' i) = ANNS.ChapterII.OrderedCech.res T.X₃.obj le_top s')
    (h : ∀ i k, ∃ a : T.X₁.obj.obj (op (U i ⊓ U k)),
      T.f.hom.app (op (U i ⊓ U k)) a =
        ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_right (b k) -
          ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_left (b i) ∧
      T.f.hom.app (op (U i ⊓ U k)) a =
        ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_right (b' k) -
          ANNS.ChapterII.OrderedCech.res T.X₂.obj inf_le_left (b' i)) :
    Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s) =
      Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm s') :=
  (Sheaf.H.map_id_apply _).symm.trans (δ_eq_of_lifts hT hT (𝟙 _) U hU s s' b b' hb hb' h)

-- The connecting class vanishes for a section with a lift on the whole space.
example {T : ShortComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})}
    (hT : T.ShortExact) (b : T.X₂.obj.obj (op ⊤)) :
    Sheaf.H.δ hT 0 1 rfl ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens X))).symm
      (T.g.hom.app (op ⊤) b)) = 0 := by
  rw [δ_eq_of_sub hT _ 0 b (sub_zero _).symm,map_zero,map_zero]

end CechConnectingTests

section ResidueTraceTests

open TopologicalSpace IsManifold SerreDuality LineCocycle

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B] [ConnectedSpace B]

-- On a curve a change of the coordinate multiplies the trace by the quotient of `e(1)`.
example (e e' : ℂ ≃L[ℂ] (Fin 1 → ℂ)) :
    (e 1 0) • canonicalTrace ℂ B e' = (e' 1 0) • canonicalTrace ℂ B e := by
  rw [canonicalTrace_eq_serreTrace,canonicalTrace_eq_serreTrace,smul_smul,smul_smul]
  congr 1
  ring

-- For the standard coordinate the constant is `-2πi`.
example (x : (canonicalLine ℂ B).cohomology 1) :
    canonicalTrace ℂ B (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm x =
      -(2 * Real.pi * Complex.I) * serreTrace B x := by
  rw [canonicalTrace_eq_serreTrace]
  simp

end ResidueTraceTests

section SphereDensityTests

open RiemannSphere LineCocycle SerreDuality ANNSComparison Filter
open scoped Topology

attribute [-instance] CommCStarAlgebra.toNormedCommRing
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The class in `exists_logForm`, the constant between the two traces and the integral of
-- the density agree for every coordinate. By `exists_logForm` the trace is also `2πi`.
example (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    canonicalTrace ℂ RiemannSphere e (-((e 1 0)⁻¹ • sphereLogClass)) =
      ∫ z : ℂ, (-2 * Complex.I) * Complex.ofReal (deriv χ (‖z‖ ^ 2)) := by
  have hi := sphere_integral_eq_residue_trace χ hs h₀ h₁ 1
  rw [one_smul,serreTrace_sphereLogClass,mul_one,mul_one] at hi
  have hc := PlaneResidue.apply_one_ne_zero e
  rw [hi,canonicalTrace_eq_serreTrace,LinearMap.smul_apply,map_neg,map_smul,
    serreTrace_sphereLogClass,smul_eq_mul,smul_eq_mul]
  field_simp

-- The density vanishes at zero, although `dz/z` has a pole there.
example (e : ℂ ≃L[ℂ] (Fin 1 → ℂ)) (χ : ℝ → ℝ) (hs : ContDiff ℝ ∞ χ)
    (h₀ : ∀ᶠ t in 𝓝 (0 : ℝ), χ t = 1) (h₁ : ∀ t : ℝ, 1 ≤ t → χ t = 0) :
    ∃ τ : closedDolbeaultForms (ScalarForm.trivialLine (coordinateAtlas ℂ RiemannSphere e)) 1 1,
      ANNS.ChapterIII.ComplexGeometry.HolBundle.Presentation.Form.point τ.val
        (ScalarForm.display (ResidueTrace.chartDisplay RiemannSphere e origin ⊤)) origin 0 = 0 := by
  obtain ⟨τ,h,-,-,-⟩ := exists_logForm e χ hs h₀ h₁
  refine ⟨τ,(h 0 0).trans ?_⟩
  have hd : deriv χ (‖(0 : ℂ)‖ ^ 2) = 0 := by
    rw [norm_zero,zero_pow two_ne_zero]
    exact (Filter.EventuallyEq.deriv_eq h₀).trans (deriv_const _ _)
  rw [hd,Complex.ofReal_zero,neg_zero,zero_div,zero_smul]

end SphereDensityTests

section CurveOrientationTests

open TauCeti RiemannSphere CurveOrientation Singular
open scoped Manifold ContDiff ComplexGeometry.RiemannSphere TauCeti.ComplexManifold

-- The first Chern class of the line of degree one has integral one.
example : hyperplane.chernPeriods (curveFundamentalClass RiemannSphere) = 1 := by
  rw [LineCocycle.chernPeriods_curveFundamentalClass, degree_hyperplane]

-- On the class of the TauCeti library the same number changes its sign.
example : hyperplane.chernPeriods (complexFundamentalClass RiemannSphere) = -1 := by
  rw [LineCocycle.chernPeriods_complexFundamentalClass, degree_hyperplane]

-- One form has integral one for the complex orientation and period one on the fundamental class.
example : ∃ σ : closedForms 𝓘(ℝ,ℂ) RiemannSphere 2,
    integralTopForm (realOrientation RiemannSphere) σ.val.val = 1 ∧
    deRhamPeriodEquiv ℂ RiemannSphere 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ)
      (curveFundamentalClass RiemannSphere) = 1 := by
  obtain ⟨c⟩ := nonempty_coordinateRadius (Classical.arbitrary RiemannSphere)
  exact ⟨c.pointForm, c.integral_pointForm,
    (deRhamPeriod_curveFundamentalClass _).trans c.integral_pointForm⟩

-- The orientation used for the integral is that of the basis `1, i`.
example (x : RiemannSphere) :
    (realOrientation RiemannSphere).orientationAt x = Complex.orientation :=
  orientationAt_realOrientation x

-- A form that is nonnegative on all pairs `v, iv` and positive on one of them has negative
-- period on the class of the TauCeti library.
example (σ : closedForms 𝓘(ℝ,ℂ) RiemannSphere 2)
    (h : ∀ x (v : ℂ), 0 ≤ σ.val.val x ![v, Complex.I * v])
    (hp : ∃ x, ∃ v : ℂ, 0 < σ.val.val x ![v, Complex.I * v]) :
    deRhamPeriodEquiv ℂ RiemannSphere 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ)
      (complexFundamentalClass RiemannSphere : IntegralHomology RiemannSphere 2) < 0 := by
  have ht := deRhamPeriod_curveFundamentalClass_pos σ h hp
  have he := map_neg (deRhamPeriodEquiv ℂ RiemannSphere 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ))
    (complexFundamentalClass RiemannSphere : IntegralHomology RiemannSphere 2)
  exact neg_pos.mp (ht.trans_eq he)

-- The boundary of the fundamental class near a point is a counterclockwise turn.
example (b : RiemannSphere) :
    (chartBoundary (chartAt ℂ b) (mem_chart_source ℂ b)).hom
      ((TopPair.ofSubset (X := TopCat.of RiemannSphere) {b}ᶜ).singularHomologyπ
        integerCoefficients.{0} 2 (curveFundamentalClass RiemannSphere)) = positiveTurn :=
  chartBoundary_curveFundamentalClass b

end CurveOrientationTests

section DeRhamCupTests

open Singular CategoryTheory TauCeti IsManifold
open scoped Manifold ContDiff MonoidalCategory

-- Two forms of degree one on a manifold that is not compact.
example (φ ψ : closedForms 𝓘(ℝ,ℂ) ℂ 1) :
    deRhamHom 𝓘(ℝ,ℂ) ℂ 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2
        ⟨SmoothForm.wedge φ.val ψ.val, SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩) =
      (TopCat.of ℂ).singularCup ℝ (λ_ (ModuleCat.of ℝ ℝ)).inv (λ_ (ModuleCat.of ℝ ℝ)).hom
        1 1 2 rfl (deRhamHom 𝓘(ℝ,ℂ) ℂ 1 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 1 φ))
          (deRhamHom 𝓘(ℝ,ℂ) ℂ 1 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 1 ψ)) :=
  deRhamHom_wedge φ ψ

-- Complex-valued forms.
example (φ ψ : complexClosedForms ℂ ℂ 1) :
    complexDeRhamHom ℂ ℂ 2 (Submodule.Quotient.mk (complexClosedWedge φ ψ)) =
      complexCup ℂ 1 1 (complexDeRhamHom ℂ ℂ 1 (Submodule.Quotient.mk φ))
        (complexDeRhamHom ℂ ℂ 1 (Submodule.Quotient.mk ψ)) :=
  complexDeRhamHom_wedge φ ψ

-- The sign. The product of two forms of degree one has the product of the two integrals on the
-- triangulated square, and not its negative.
example {φ ψ : FlatForm 1 1} (hφ : ContDiffOn ℝ 1 φ (fullSimplex 1))
    (hψ : ContDiffOn ℝ 1 ψ (fullSimplex 1)) :
    shuffleValue (𝟙 (ModuleCat.of ℝ ℝ ⊗ ModuleCat.of ℝ ℝ)) rfl rfl φ ψ
        (SSet.stdSimplex.objEquiv.symm (𝟙 _)) (SSet.stdSimplex.objEquiv.symm (𝟙 _)) =
      (flatIntegral φ * flatIntegral ψ) • 𝟙 (ModuleCat.of ℝ ℝ ⊗ ModuleCat.of ℝ ℝ) :=
  shuffleValue_eq _ 2 rfl hφ hψ

-- The pullback of a product by a smooth map between different manifolds, in all degrees.
example {k l : ℕ} (φ : complexClosedForms ℂ ℂ k) (ψ : complexClosedForms ℂ ℂ l) {f : ℝ → ℂ}
    (hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ f) :
    complexDeRhamPullback hf (k + l) (Submodule.Quotient.mk (complexClosedWedge φ ψ)) =
      Submodule.Quotient.mk (complexClosedWedge (complexClosedPullback hf k φ)
        (complexClosedPullback hf l ψ)) := by
  rw [← complexDeRhamProduct_mk, ← complexDeRhamProduct_mk, complexDeRhamPullback_product]
  rfl

-- The product of two classes of degree one.
example (φ ψ : closedForms 𝓘(ℝ,ℂ) ℂ 1) :
    deRhamProduct 𝓘(ℝ,ℂ) ℂ 1 1 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 1 φ)
        (deRhamCohomology.mk 𝓘(ℝ,ℂ) 1 ψ) =
      deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 ⟨SmoothForm.wedge φ.val ψ.val,
        SmoothForm.wedge_mem_closedForms φ.property ψ.property⟩ :=
  deRhamProduct_mk φ ψ

example {f : ℝ → ℂ} (hf : ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℂ) ∞ f) (a : ComplexDeRham ℂ ℂ 1) :
    complexDeRhamHom ℝ ℝ 1 (complexDeRhamPullback hf 1 a) =
      TopCat.singularCohomologyMap (TopCat.ofHom ⟨f, hf.continuous⟩) 1
        (complexDeRhamHom ℂ ℂ 1 a) :=
  complexDeRhamHom_pullback hf 1 a

end DeRhamCupTests

section SmoothFormTests

open TauCeti TauCeti.SmoothAlmostComplexStructure FormComparison
open scoped TauCeti.ComplexManifold

open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame in
private theorem realize_letter (s : Side) (u : ComplexTangent.H 1)
    (v : Fin 1 → ComplexTangent.H 1) :
    realize 1 (gen s u) v = evalOne (v 0) (letter s u) := by
  have h : gen s u = ExteriorAlgebra.ιMulti ℂ 1 ![letter s u] := by
    simp [gen, ExteriorAlgebra.ιMulti_apply]
  rw [h, realize_apply, evaluate_det, Matrix.det_fin_one]
  rfl

open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame in
-- On the complex line, `(dz ∧ dz̄)(v, w) = v w̄ - w v̄`, as a wedge product of `dz` and `dz̄`.
example (v w : ComplexTangent.H 1) :
    complexWedge (realize 1 (gen .hol (OneOne.e 0))) (realize 1 (gen .anti (OneOne.e 0))) ![v, w] =
      v 0 * star (w 0) - w 0 * star (v 0) := by
  rw [ContinuousAlternatingMap.pairedWedge_apply_one_one]
  simp [realize_letter, Frame.hol, Frame.anti, OneOne.e]

-- `d = ∂ + ∂̄` for one-forms in dimension two, where integrability matters.
example (φ : SmoothForm 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ℂ 1) : mextDerivₗ 𝓘(ℝ,ℂ × ℂ) 1 φ =
    (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).del φ + (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)).delBar φ :=
  mextDerivₗ_eq_del_add_delBar φ

-- The wedge product of two `(0,1)`-forms has type `(0,2)`.
example {φ ψ : SmoothForm 𝓘(ℝ,ℂ × ℂ) (ℂ × ℂ) ℂ 1}
    (hφ : φ.IsOfType (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) 0 1)
    (hψ : ψ.IsOfType (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) 0 1) :
    (SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) φ ψ).IsOfType
      (ofComplexManifold (ℂ × ℂ) (ℂ × ℂ)) 0 2 :=
  isOfType_wedgeWith hφ hψ

-- Every `∂̄`-closed smooth form of type `(p, q)` is given by a closed form in coordinate displays.
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] {n p q : ℕ}
    (e : E ≃L[ℂ] (Fin n → ℂ)) (φ : typedForms E M p q)
    (hφ : (ofComplexManifold E M).delBar φ.val = 0) :
    (trivialData E M e).dbar ⊤ p q ((formEquiv e p q).symm φ) = 0 := by
  apply (formEquiv e p (q + 1)).injective
  refine Subtype.ext ((formEquiv_dbar e _).trans ?_)
  rw [LinearEquiv.apply_symm_apply, hφ]
  exact (congrArg Subtype.val (LinearEquiv.map_zero (formEquiv e p (q + 1)))).symm

end SmoothFormTests

section HermitianMetricTests

open TauCeti TauCeti.SmoothAlmostComplexStructure FormComparison
open scoped TauCeti.ComplexManifold

-- For every metric, a form of type `(p, 1)` is a harmonic form plus `∂̄ψ` plus `∂̄*χ`.
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
    {p : ℕ} (g : HermitianMetric E M) (φ : typedForms E M p 1) :
    ∃ η ∈ g.harmonicForms p 1, ∃ (ψ : typedForms E M p 0) (χ : typedForms E M p 2),
      φ = η + (HermitianMetric.typedDelBar E M p 0 ψ + g.delBarAdjoint χ) := by
  have h : φ ∈ g.harmonicForms p 1 ⊔ (HermitianMetric.delBarRange E M p 1 ⊔
      g.delBarAdjointRange p 1) := by
    rw [(g.delBar_decomposition p 1).2.1.sup_eq_top]
    exact Submodule.mem_top
  obtain ⟨η, hη, ζ, hζ, rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨_, ⟨ψ, rfl⟩, _, ⟨χ, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hζ
  exact ⟨η, hη, ψ, χ, rfl⟩

open ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame ANNS.ChapterIII.Bidegree.FiberHodge in
-- On `ℂ²` with the standard matrix, `(ΛL - LΛ) α = α` for one-forms.
example (α : Alt 2 1) : realize 1
    (lower (Lefschetz.standard 2) (wedgeOp (Lefschetz.standard 2) (encode α)) -
      wedgeOp (Lefschetz.standard 2) (lower (Lefschetz.standard 2) (encode α))) = α :=
  Lefschetz.realize_commutator_standard α

open ANNS.ChapterIII.Bidegree.FiberHodge in
-- On `ℂ²` with the standard matrix, `ΛL(1) = 2`.
example : lower (Lefschetz.standard 2) (wedgeOp (Lefschetz.standard 2) 1) = (2 : ℂ) • 1 :=
  Lefschetz.lower_wedge_one

open ANNS.ChapterIII ANNS.ChapterIII.Bidegree ANNS.ChapterIII.Bidegree.Frame in
-- The standard fundamental form on `ℂ` is `dx ∧ dy`, with value one on `(1, i)`.
example : realize 2 (ppForm ANNS.ChapterIII.OneOne.singleRow (Lefschetz.standard 1))
    ![fun _ ↦ 1, fun _ ↦ Complex.I] = 1 := by
  rw [Lefschetz.standard_form]
  simp

-- On a Kähler manifold, `dφ = 0` and `d*φ = 0` make the `∂̄`-Laplacian of `φ` vanish.
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] {k : ℕ}
    {g : HermitianMetric E M} (hg : g.IsKahler)
    (φ : SmoothForm 𝓘(ℝ,E) M ℂ (k + 1)) (hd : mextDerivₗ 𝓘(ℝ,E) (k + 1) φ = 0)
    (hs : g.extDerivStar φ = 0) :
    (ofComplexManifold E M).delBar (g.delBarStar φ) +
      g.delBarStar ((ofComplexManifold E M).delBar φ) = 0 := by
  have h := HermitianMetric.laplacian_eq_two_delBar hg φ
  rw [hd, hs, map_zero, map_zero, add_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero

-- On a Kähler manifold, a `∂̄`-closed one-form satisfies `∂*φ = 0`.
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    {g : HermitianMetric E M} (hg : g.IsKahler)
    (φ : SmoothForm 𝓘(ℝ,E) M ℂ 1) (hd : (ofComplexManifold E M).delBar φ = 0) :
    g.delStar φ = 0 := by
  have h := HermitianMetric.lefschetzAdjoint_delBar_one hg φ
  rw [hd, map_zero] at h
  exact (smul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)

end HermitianMetricTests

section LefschetzProductTests

open scoped TauCeti.ComplexManifold

-- Multiplication by a class needs neither a Kähler metric nor compactness.
example {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [SigmaCompactSpace M] [T2Space M] {k : ℕ} (c : ComplexDeRham E M 2) (a : ComplexDeRham E M k) :
    classLefschetz c k a = Singular.complexDeRhamProduct E M k 2 a c :=
  classLefschetz_apply c a

end LefschetzProductTests

section HodgeTests

open Module
open scoped TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]
  {g : HermitianMetric E M} (hg : g.IsKahler)
include hg

-- The third Betti number of a compact Kähler manifold is `2 (h^{0,3} + h^{1,2})`.
example : bettiNumber M 3 = ((2 * (hodgeNumber E M 0 3 + hodgeNumber E M 1 2) : ℕ) : ℕ∞) := by
  rw [bettiNumber_eq_sum_hodgeNumber ⟨g, hg⟩]
  congr 1
  change hodgeNumber E M 0 3 + (hodgeNumber E M 1 2 + (hodgeNumber E M 2 1 +
    (hodgeNumber E M 3 0 + 0))) = _
  rw [hodgeNumber_symm ⟨g, hg⟩ 2 1, hodgeNumber_symm ⟨g, hg⟩ 3 0]
  ring

-- An exact form of type `(1, 1)` is `∂∂̄f` for a function `f`.
example {φ : SmoothForm 𝓘(ℝ,E) M ℂ 2}
    (hφ : φ.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 1 1)
    (hx : φ ∈ complexExactForms E M 2) : ∃ f : SmoothForm 𝓘(ℝ,E) M ℂ 0,
      φ = (SmoothAlmostComplexStructure.ofComplexManifold E M).del
        ((SmoothAlmostComplexStructure.ofComplexManifold E M).delBar f) :=
  HermitianMetric.del_delBar_of_exact hg hφ hx

omit hg in
-- A compact complex manifold whose first or third Betti number is one has no Kähler metric.
example (h : finrank ℤ (IntegralHomology M 1) = 1 ∨ finrank ℤ (IntegralHomology M 3) = 1) :
    ¬ ∃ g : HermitianMetric E M, g.IsKahler := by
  rintro ⟨g, hg⟩
  rcases h with h | h
  · have := even_finrank_integralHomology ⟨g, hg⟩ (k := 1) (by decide)
    rw [h] at this
    exact absurd this (by decide)
  · have := even_finrank_integralHomology ⟨g, hg⟩ (k := 3) (by decide)
    rw [h] at this
    exact absurd this (by decide)

-- Below the middle degree the Betti numbers of a compact Kähler manifold satisfy `b_k ≤ b_(k+2)`.
example {k : ℕ} (hk : k + 1 ≤ finrank ℂ E) :
    finrank ℤ (IntegralHomology M k) ≤ finrank ℤ (IntegralHomology M (k + 2)) := by
  have := finite_complexDeRham E M (k + 2)
  rw [← finrank_complexDeRham_eq_finrank_integralHomology (E := E) (M := M),
    ← finrank_complexDeRham_eq_finrank_integralHomology (E := E) (M := M)]
  exact LinearMap.finrank_le_finrank_of_injective (lefschetz_injective hg (r := 1) hk)

-- On a compact Kähler surface the product with the Kähler class is bijective from `H^1` to `H^3`.
example (hE : finrank ℂ E = 2) : Function.Bijective (classLefschetz hg.kahlerClass 1) := by
  have h := hard_lefschetz hg (k := 1) (by omega)
  rw [hE] at h
  exact h

-- On a compact Kähler surface a class of degree two is the sum of a primitive class and a multiple
-- of the Kähler class by a class of degree zero.
example (hE : finrank ℂ E = 2) (a : ComplexDeRham E M 2) : ∃ p : ComplexDeRham E M 2,
    classLefschetz hg.kahlerClass 2 p = 0 ∧
      ∃ c : ComplexDeRham E M 0, a = p + classLefschetz hg.kahlerClass 0 c := by
  have h := Lefschetz.isCompl_primitive (k := 0) (fun _ ↦ hard_lefschetz hg) hE.ge
  obtain ⟨p, hp, _, ⟨c, rfl⟩, hs⟩ := Submodule.mem_sup.mp
    (h.sup_eq_top.ge (Submodule.mem_top (x := a)))
  rw [Lefschetz.primitive, hE] at hp
  exact ⟨p, hp, c, hs.symm⟩

end HodgeTests

section OneOneTests

open scoped TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M] [CompactSpace M] [T2Space M]

-- The sum of two integral classes of type `(1, 1)` is the first Chern class of a line bundle.
example (a b : Singular.IntegralCohomology M 2)
    (ha : integralDeRhamClass E a ∈ hodgePiece E M 2 1 1)
    (hb : integralDeRhamClass E b ∈ hodgePiece E M 2 1 1) :
    ∃ L : LineCocycle E M M, L.firstChernLift = a + b := by
  refine lefschetz_one_one _ ?_
  rw [integralDeRhamClass_add]
  exact Submodule.add_mem _ ha hb

omit [CompactSpace M] in
-- The manifold need not be compact: if the de Rham class of an integral class contains a closed form
-- of type `(2, 0)`, then the integral class is the first Chern class of a line bundle.
example [LocallyCompactSpace M] [SecondCountableTopology M]
    (a : Singular.IntegralCohomology M 2) (φ : complexClosedForms E M 2)
    (hφ : φ.val.IsOfType (SmoothAlmostComplexStructure.ofComplexManifold E M) 2 0)
    (h : deRhamClass E M 2 φ = integralDeRhamClass E a) :
    ∃ L : LineCocycle E M M, L.firstChernLift = a :=
  exists_firstChern_of_typeProjection_eq_zero a φ (hφ.typeProjection_of_ne (by simp)) h

end OneOneTests

namespace IndexTests

open SurfaceAnalysis.Pointwise HermitianMetric TauCeti.ComplexManifold

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X] [T2Space X] [CompactSpace X]
  [ConnectedSpace X] (hE : finrank ℂ E = 2)

-- Both Hodge index conclusions can be used with existence of a Kähler metric alone.
example (hK : ∃ g : HermitianMetric E X, g.IsKahler) :
    sigPos (oneOneIntersectionForm X hE).toQuadraticMap = 1 ∧
      sigNeg (oneOneIntersectionForm X hE).toQuadraticMap + 1 = hodgeNumber E X 1 1 :=
  hodge_index hE hK

example (hK : ∃ g : HermitianMetric E X, g.IsKahler)
    {a b : deRhamCohomology 𝓘(ℝ, E) X 2} (ha : a ∈ realHodgePiece E X 2 1)
    (hb : b ∈ realHodgePiece E X 2 1) (hb₀ : 0 < deRhamIntersectionForm X hE b b)
    (ho : deRhamIntersectionForm X hE a b = 0) (hne : a ≠ 0) :
    deRhamIntersectionForm X hE a a < 0 :=
  intersectionForm_neg_of_orthogonal hE hK ha hb hb₀ ho hne

/-- The positive and the negative part of the signature add up to the dimension of the space of real
classes of type `(1, 1)`. -/
example {g : HermitianMetric E X} (hg : g.IsKahler) :
    sigPos (oneOneIntersectionForm X hE).toQuadraticMap +
      sigNeg (oneOneIntersectionForm X hE).toQuadraticMap =
        finrank ℝ (realHodgePiece E X 2 1) := by
  obtain ⟨h₁, h₂⟩ := hodge_index hE ⟨g, hg⟩
  rw [finrank_realHodgePiece ⟨g, hg⟩ (show 1 + 1 = 2 from rfl), ← h₂, h₁, add_comm]

/-- If `h^{1,1} = 1`, then the intersection form has no negative part on the real classes of type
`(1, 1)`. -/
example {g : HermitianMetric E X} (hg : g.IsKahler) (h : hodgeNumber E X 1 1 = 1) :
    sigNeg (oneOneIntersectionForm X hE).toQuadraticMap = 0 := by
  have := (hodge_index hE ⟨g, hg⟩).2
  omega

/-- The topological intersection form of two closed forms is the integral of their product. -/
example (σ τ : closedForms 𝓘(ℝ, E) X 2) :
    surfaceRealIntersectionForm X hE
        (deRhamRestriction E 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 σ))
        (deRhamRestriction E 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 τ)) =
      integralTopForm (surfaceOrientation E X hE) (RoughForm.wedge σ.val.val τ.val.val) :=
  (surfaceRealIntersectionForm_eq_integrated hE σ τ).trans (integrated_apply hE σ.val τ.val)

/-- The intersection number of two line bundles from closed forms with the periods of their first
Chern classes. -/
example {ι κ : Type} (L : LineCocycle E X ι) (K : LineCocycle E X κ)
    (σ τ : closedForms 𝓘(ℝ, E) X 2)
    (hσ : ∀ c, deRhamPeriodEquiv E X 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 σ) c = L.chernPeriods c)
    (hτ : ∀ c, deRhamPeriodEquiv E X 2 (deRhamCohomology.mk 𝓘(ℝ, E) 2 τ) c = K.chernPeriods c) :
    integrated X hE σ.val τ.val = L.intersectionNumber hE K := by
  rw [← deRhamIntersectionForm_realDeRhamClass]
  exact period_product_eq_intersectionNumber hE L K _ _ hσ hτ

/-- On the real classes of type `(1, 1)` orthogonal to a class of positive square, only zero has
square zero. -/
example {g : HermitianMetric E X} (hg : g.IsKahler) {a b : deRhamCohomology 𝓘(ℝ, E) X 2}
    (ha : a ∈ realHodgePiece E X 2 1) (hb : b ∈ realHodgePiece E X 2 1)
    (hb₀ : 0 < deRhamIntersectionForm X hE b b) (ho : deRhamIntersectionForm X hE a b = 0)
    (h : deRhamIntersectionForm X hE a a = 0) : a = 0 :=
  by_contra fun hne ↦ (intersectionForm_neg_of_orthogonal hE ⟨g, hg⟩ ha hb hb₀ ho hne).ne h

/-- A closed four-form with integral zero has period zero on the fundamental class. -/
example (σ : closedForms 𝓘(ℝ, E) X 4)
    (h : integralTopForm (surfaceOrientation E X hE) σ.val.val = 0) :
    deRhamPeriodEquiv E X 4 (deRhamCohomology.mk 𝓘(ℝ, E) 4 σ) (surfaceFundamentalClass X hE) = 0 :=
  (deRhamPeriod_surfaceFundamentalClass hE σ).trans h

end IndexTests

section AlgebraicDolbeaultTests

open HermitianMetric FormComparison
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {p q : ℕ}

-- These quotient facts need no compactness, Hausdorff condition, or metric.
example : typedDolbeaultBoundaries E M p 0 = ⊥ := typedDolbeaultBoundaries_zero
example (ψ : typedForms E M p q) :
    typedDolbeaultClassOf E M p (q + 1)
      ⟨typedDelBar E M p q ψ, typedDelBar_typedDelBar ψ⟩ = 0 := typedDolbeaultClassOf_exact ψ

end AlgebraicDolbeaultTests

section TypedDolbeaultTests

open HermitianMetric FormComparison
open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [CompactSpace M] [T2Space M]
  {p q : ℕ}

-- Finiteness of complex de Rham cohomology and Hodge pieces requires no Kähler metric.
example (k : ℕ) : Module.Finite ℂ (ComplexDeRham E M k) := finite_complexDeRham E M k
example (k p q : ℕ) : Module.Finite ℂ (hodgePiece E M k p q) := finite_hodgePiece E M k p q
example (k p : ℕ) : Module.Finite ℝ (realHodgePiece E M k p) :=
  finite_realHodgePiece (E := E) (M := M) k p

example (k : ℕ) : finrank ℂ (ComplexDeRham E M k) =
    finrank ℤ (IntegralHomology M k) :=
  finrank_complexDeRham_eq_finrank_integralHomology k
example {k l : ℕ} (h : k + l = 2 * finrank ℂ E) :
    finrank ℂ (ComplexDeRham E M k) = finrank ℂ (ComplexDeRham E M l) :=
  finrank_complexDeRham_dual h

-- A bidegree whose sum differs from the total degree gives the zero Hodge piece.
example : hodgePiece E M 3 1 0 = ⊥ := hodgePiece_eq_bot_of_ne (by decide)

-- Conjugation exchanges Hodge types even when their sum differs from the total degree.
example (a : ComplexDeRham E M 3) :
    conjDeRham a ∈ hodgePiece E M 3 0 1 ↔ a ∈ hodgePiece E M 3 1 0 :=
  conjDeRham_mem_hodgePiece

-- A closed typed form represents its Dolbeault class in sheaf cohomology.
example (φ : typedDolbeaultCycles E M p q) :
    typedDolbeaultEquiv E M p q (typedDolbeaultClassOf E M p q φ) =
      typedDolbeaultClass E M p q φ := typedDolbeaultEquiv_class φ

-- In degree zero there are no boundaries from a negative degree.
example : typedDolbeaultBoundaries E M p 0 = ⊥ := typedDolbeaultBoundaries_zero

-- Every exact form represents zero in the quotient.
example (ψ : typedForms E M p q) :
    typedDolbeaultClassOf E M p (q + 1)
      ⟨typedDelBar E M p q ψ, typedDelBar_typedDelBar ψ⟩ = 0 := typedDolbeaultClassOf_exact ψ

-- The Hodge isomorphism has the same value for any witnesses of a Kähler metric.
example (h₁ h₂ : ∃ g : HermitianMetric E M, g.IsKahler)
    (φ : typedForms E M p q) (hc : φ.val ∈ complexClosedForms E M (p + q)) :
    hodgePieceEquiv h₁ ⟨_, class_mem_hodgePiece φ hc⟩ =
      hodgePieceEquiv h₂ ⟨_, class_mem_hodgePiece φ hc⟩ := by
  rw [hodgePieceEquiv_class]

-- The Hodge isomorphism sends a representative directly to its Dolbeault class.
example (hK : ∃ g : HermitianMetric E M, g.IsKahler)
    (φ : typedForms E M p q) (hc : φ.val ∈ complexClosedForms E M (p + q)) :
    hodgePieceEquiv hK ⟨_, class_mem_hodgePiece φ hc⟩ =
      typedDolbeaultClass E M p q ⟨φ, typedDelBar_of_closed hc⟩ :=
  hodgePieceEquiv_class hK φ hc

-- The direct-sum map is the sum of the inclusions of its pieces.
example (hK : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ)
    (a : DirectSum (Finset.antidiagonal k)
      (fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2)) :
    hodgeEquiv hK k a = (DirectSum.coeLinearMap
      fun pq : Finset.antidiagonal k ↦ hodgePiece E M k pq.val.1 pq.val.2) a :=
  hodgeEquiv_apply hK k a

-- The direct-sum map is independent of the witness of a Kähler metric.
example (h₁ h₂ : ∃ g : HermitianMetric E M, g.IsKahler) (k : ℕ)
    (a : DirectSum (Finset.antidiagonal k)
      (fun pq ↦ hodgePiece E M k pq.val.1 pq.val.2)) :
    hodgeEquiv h₁ k a = hodgeEquiv h₂ k a := by
  simp only [hodgeEquiv_apply]

section BundleCoordinates

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry ANNSComparison HolBundle HolBundle.Presentation

variable [MeasurableSpace M] [BorelSpace M]
  {n r : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ)) (g : HermitianMetric E M)
  {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (ComplexTangent.H r) V)]
  {P : Presentation (coordinateAtlas E M e) V r} (h : P.Metric)

-- The fixed presentation uses the same metric as the arbitrary-coordinate construction.
example : g.toFundamentalInCoordinates (modelCoordinates E) = g.toFundamental := rfl

-- An arbitrary presentation and the metric induced by g satisfy the bundle decomposition.
example (p q : ℕ) : FiniteDimensional ℂ (Hodge.harmonic (g.toFundamentalInCoordinates e) h p q) :=
  (presentation_decomposition_of_coordinates e (g.toFundamentalInCoordinates e) h p q).1

variable {N : SheafOfModules.{0} (holomorphicStructureSheaf E M)} (hf : HasFrames E M N r)
  (hN : (framedBundle E M e N hf).data.Metric)

-- The same arbitrary-coordinate specialization works for a bundle recovered from frames.
example (p q : ℕ) : FiniteDimensional ℂ (Hodge.harmonic (g.toFundamentalInCoordinates e) hN p q) :=
  (bundle_decomposition_of_coordinates (e := e) hf (g.toFundamentalInCoordinates e) hN p q).1

section FixedBundleDecomposition

variable {P₀ : Presentation (coordinateAtlas E M (modelCoordinates E)) V r} (h₀ : P₀.Metric)

-- Recover all six assertions of the presentation decomposition in their original order.
example (p q : ℕ) :
    FiniteDimensional ℂ (Hodge.harmonic g.toFundamental h₀ p q) ∧
      IsCompl (Hodge.harmonic g.toFundamental h₀ p q)
        (Hodge.exactForms P₀ p q ⊔ Hodge.coexactForms g.toFundamental h₀ p q) ∧
      Disjoint (Hodge.exactForms P₀ p q) (Hodge.coexactForms g.toFundamental h₀ p q) ∧
      Hodge.Orthogonal g.toFundamental h₀ p q (Hodge.harmonic g.toFundamental h₀ p q)
        (Hodge.exactForms P₀ p q) ∧
      Hodge.Orthogonal g.toFundamental h₀ p q (Hodge.harmonic g.toFundamental h₀ p q)
        (Hodge.coexactForms g.toFundamental h₀ p q) ∧
      Hodge.Orthogonal g.toFundamental h₀ p q (Hodge.exactForms P₀ p q)
        (Hodge.coexactForms g.toFundamental h₀ p q) := by
  let d := presentation_decomposition g h₀ p q
  exact ⟨d.finiteDimensional, d.isCompl, d.disjointExactCoexact, d.harmonicOrthogonalExact,
    d.harmonicOrthogonalCoexact, d.exactOrthogonalCoexact⟩

variable (hfixed : (framedBundle E M (modelCoordinates E) N hf).data.Metric)

-- The same named properties are available for the bundle recovered from local frames.
example (p q : ℕ) : FiniteDimensional ℂ (Hodge.harmonic g.toFundamental hfixed p q) :=
  (bundle_decomposition g hf hfixed p q).finiteDimensional

example (p q : ℕ) : IsCompl (Hodge.harmonic g.toFundamental hfixed p q)
    (Hodge.exactForms (framedBundle E M (modelCoordinates E) N hf).data p q ⊔
      Hodge.coexactForms g.toFundamental hfixed p q) :=
  (bundle_decomposition g hf hfixed p q).isCompl

end FixedBundleDecomposition

end BundleCoordinates

end TypedDolbeaultTests

section ManifoldAssumptions

open scoped Manifold ContDiff TauCeti.ComplexManifold

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

-- Algebraic dimension is defined without a connectedness assumption.
example : Cardinal := algebraicDimension E M

-- Reproduce the earlier connected definition in the same environment.
private def legacyAlgebraicDimension [ConnectedSpace M] : Cardinal :=
  Algebra.trdeg ℂ (meromorphicFunctions E M)

example [ConnectedSpace M] : algebraicDimension E M = legacyAlgebraicDimension (E := E) (M := M) := rfl

-- Positive algebraic dimension provides transcendental and nonconstant meromorphic functions.
example (h : algebraicDimension E M ≠ 0) :
    ∃ f : meromorphicFunctions E M, Transcendental ℂ f :=
  exists_transcendental_meromorphicFunction E M h

example (h : algebraicDimension E M ≠ 0) :
    ∃ f : meromorphicFunctions E M, ∀ c : ℂ, f ≠ algebraMap ℂ (meromorphicFunctions E M) c :=
  exists_nonconstant_meromorphicFunction E M h

-- The dimension bound holds without a connectedness assumption.
example [CompactSpace M] [T2Space M] :
    algebraicDimension E M ≤ (finrank ℂ E : Cardinal) := algebraicDimension_le_finrank E M

-- Integration of smooth two-forms requires compactness but no Hausdorff assumption.
example [CompactSpace M] (h : finrank ℂ E = 2) :
    LinearMap.BilinForm ℝ (TauCeti.SmoothForm 𝓘(ℝ, E) M ℝ 2) :=
  SurfaceAnalysis.Pointwise.integrated M h

-- The Lefschetz theorem derives paracompactness from its other assumptions.
example [T2Space M] [SigmaCompactSpace M] (a : Singular.IntegralCohomology M 2)
    (h : integralDeRhamClass E a ∈ hodgePiece E M 2 1 1) :
    ∃ L : LineCocycle E M M,
      @LineCocycle.firstChernLift E M M _ _ _ _ _
        (paracompactSpace_of_sigmaCompact_complexManifold E) L = a := lefschetz_one_one a h

example [T2Space M] [SigmaCompactSpace M] (a : Singular.IntegralCohomology M 2)
    (φ : complexClosedForms E M 2)
    (hφ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeProjection 0 2 φ.val = 0)
    (h : deRhamClass E M 2 φ = integralDeRhamClass E a) :
    ∃ L : LineCocycle E M M,
      @LineCocycle.firstChernLift E M M _ _ _ _ _
        (paracompactSpace_of_sigmaCompact_complexManifold E) L = a :=
  exists_firstChern_of_typeProjection_eq_zero a φ hφ h

-- Existing callers may retain their paracompactness instance and the original conclusion.
example [T2Space M] [SigmaCompactSpace M] [ParacompactSpace M]
    (a : ANNS.AlgebraicTopology.SingularCohomology M ℤ 2)
    (h : integralDeRhamClass E ((Singular.integralCohomologyEquiv M 2).symm a) ∈ hodgePiece E M 2 1 1) :
    ∃ L : LineCocycle E M M, L.firstChern = a := by
  obtain ⟨L, hL⟩ := lefschetz_one_one ((Singular.integralCohomologyEquiv M 2).symm a) h
  refine ⟨L, ?_⟩
  have hc := congrArg (Singular.integralCohomologyEquiv M 2) hL
  simpa only [L.integralCohomologyEquiv_firstChernLift, LinearEquiv.apply_symm_apply] using hc

example [T2Space M] [SigmaCompactSpace M] [ParacompactSpace M]
    (a : ANNS.AlgebraicTopology.SingularCohomology M ℤ 2) (φ : complexClosedForms E M 2)
    (hφ : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E M).typeProjection 0 2 φ.val = 0)
    (h : deRhamClass E M 2 φ = integralDeRhamClass E ((Singular.integralCohomologyEquiv M 2).symm a)) :
    ∃ L : LineCocycle E M M, L.firstChern = a := by
  obtain ⟨L, hL⟩ := exists_firstChern_of_typeProjection_eq_zero
    ((Singular.integralCohomologyEquiv M 2).symm a) φ hφ h
  refine ⟨L, ?_⟩
  have hc := congrArg (Singular.integralCohomologyEquiv M 2) hL
  simpa only [L.integralCohomologyEquiv_firstChernLift, LinearEquiv.apply_symm_apply] using hc

end ManifoldAssumptions

section SerreFormInterface

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open SerreDuality TopologicalSpace

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  {A : Atlas X} {n r q l : ℕ} {b : A.Pure n} {B : HolBundle.Object A r}
  (g G : Fundamental.Metric b)

-- The linear trace agrees with the original trace for any Borel measurable structure.
example [MeasurableSpace X] [BorelSpace X] : dolbeaultTrace g = formTrace g :=
  dolbeaultTrace_eq_formTrace g

example : dolbeaultTrace g = dolbeaultTrace G := dolbeaultTrace_independent g G

variable (v : closedDolbeaultForms B.data 0 q)
  (w : closedDolbeaultForms (Dual.bundle B.data).data n l)

-- The representative integral retains the original order and evaluation of the forms.
example :
    let := borel X
    let : BorelSpace X := ⟨rfl⟩
    serreFormIntegral g v w = (Partners.evaluation B.data).flip.integrate g v.val w.val := rfl

example : serreFormIntegral g v w = serreFormIntegral G v w :=
  serreFormIntegral_independent g G v w

end SerreFormInterface

section SerreIntegralSigmaCompact

open ANNS.ChapterIII ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation
open SerreDuality

variable {X : Type} [TopologicalSpace X] [SigmaCompactSpace X] {A : Atlas X}
  {n r q l : ℕ} {b : A.Pure n} {B : HolBundle.Object A r} (g : Fundamental.Metric b)
  (v : closedDolbeaultForms B.data 0 q) (w : closedDolbeaultForms (Dual.bundle B.data).data n l)

-- The representative integral itself needs only sigma-compactness.
example : ℂ := serreFormIntegral g v w

end SerreIntegralSigmaCompact

section CurveBettiWithoutConnectedness

open scoped Manifold ContDiff TauCeti.ComplexManifold

variable (B : Type) [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [CompactSpace B] [T2Space B]

example : firstBettiNumber B = ((2 * curveGenus B : ℕ) : ℕ∞) :=
  firstBettiNumber_eq_two_mul_curveGenus B

end CurveBettiWithoutConnectedness

section EulerSurfaceWithoutFiniteDimensionalInstance

open Module
open scoped Manifold ContDiff

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ∞ X]

-- The surface predicates contain the dimension condition used in the proofs.
example (h : IsK3Surface E X) : topologicalEulerChar X = 24 ↔ bettiNumber X 2 = 22 :=
  h.eulerChar_eq_twentyFour_iff

example (h : IsEnriquesSurface E X) : topologicalEulerChar X = 12 ↔ bettiNumber X 2 = 10 :=
  h.eulerChar_eq_twelve_iff

example [CompactSpace X] [T2Space X] [ConnectedSpace X] (d : finrank ℂ E = 2)
    (hk : kodairaDimension E X = 0) :
    topologicalEulerChar X = 0 ↔ IsMinimalSurface E X ∧ firstBettiNumber X ≠ 0 :=
  eulerChar_zero_iff_of_kodaira_zero d hk

end EulerSurfaceWithoutFiniteDimensionalInstance

section ChartedEulerExamples

open Module
universe u v
variable {E : Type u} {X : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]

-- Hausdorff charts suffice, without compactness or a smooth manifold structure.
example : topologicalEulerChar X = ∑ i ∈ Finset.range (finrank ℝ E + 1),
    (-1 : ℤ) ^ i * (bettiNumber X i).toNat :=
  topologicalEulerChar_eq_sum_bettiNumber X

end ChartedEulerExamples

section TopologicalEulerExamples

-- Existing finite CW calculations can use the new characteristic by rewriting.
example (X : Type) [TopologicalSpace X] [FiniteCWType X] :
    topologicalEulerChar X = TauCeti.eulerChar X := by
  rw [topologicalEulerChar_eq_eulerChar]

end TopologicalEulerExamples

/-! Regular fibers, elliptic fibrations and class VII surfaces. -/

open Function CategoryTheory LineCocycle CurveDivisor

section VII

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {S : Set X}

example (h : IsClassVII E X) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hne : S.Nonempty) :
    @HasPuncturedCover E X _ _ h.1.nontrivial_model _ _ :=
  h.hasPuncturedCover_of_curve hb hS hne

example [Nontrivial E] (h : IsClassVII E X) (hb : bettiNumber X 2 = 0)
    (hS : IsAnalyticHypersurface E S) (hne : S.Nonempty) : HasPuncturedCover E X :=
  h.hasPuncturedCover_of_curve hb hS hne

end VII

section Fiber

variable {E F M : Type} {B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (e : E ≃ₗ[ℂ] F × ℂ) (hF : Module.finrank ℂ F = 2)
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
  (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hb : bettiNumber M 2 = 0)

example : let A := regularFiberAtlas e hp b hy
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    IsMinimalSurface F ↥(p ⁻¹' {b}) ∧
      (canonicalLine F ↥(p ⁻¹' {b})).rationalFirstChern = 0 ∧
      complexEulerClass F (TangentSpace 𝓘(ℂ,F) : ↥(p ⁻¹' {b}) → Type) (r := 1) hF = 0 ∧
      topologicalEulerChar ↥(p ⁻¹' {b}) = 0 := by
  have hD : finrank ℂ E = 3 := by simpa [finrank_prod, hF] using e.finrank_eq
  let A := regularSurfaceFiberAtlas hD hF hp b hy
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  let z := regularFiber_surface_invariants hD hF hp b hy hb
  exact ⟨z.minimal, z.canonicalFirstChern, z.tangentEuler, z.topologicalEuler⟩

end Fiber

section Classification

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  [PreconnectedSpace X] {p : X → B}
  (f : IsEllipticFibration E p) (b : B)

example : 0 < f.fiberMultiplicity b := f.fiberMultiplicity_pos b

example (i : ↥(divisorComponents (fiberDivisorSection f.holomorphic b))) :
    (f.isCompactFiberDivisor b).weight i = f.fiberMultiplicity b * f.fiberPrimitiveWeight b i :=
  f.fiberWeight_eq_mul_primitiveWeight b i

example [CompactSpace X] [Nontrivial B] :
    f.fiberMultiplicity b = fiberMultiplicity f.holomorphic f.surjective b :=
  f.fiberMultiplicity_eq b

example [CompactSpace X] [T2Space X] (hm : IsRelativelyMinimal E p) :
    ∃! ty, f.FiberGeometry b ty := by
  obtain ⟨ty, ht⟩ := f.fiberGeometry_exists b hm
  exact ⟨ty, ht, fun _ h ↦ f.fiberGeometry_unique b h ht⟩

end Classification

example {B κ : Type*} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
    (R : LineCocycle ℂ B κ) : R.homCanonical = R.homLine (canonicalLine ℂ B) := rfl

section Dual

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p)

-- Recover the shorter formula with its original local notation.
example :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      let A := R.homLine (canonicalLine ℂ B)
      A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      Nonempty (((A.pullback f.holomorphic).tensor
        (multipleFiberLine f.holomorphic f.surjective)).Iso (canonicalLine E X)) ∧
      ∀ k : ℕ, plurigenus E X k =
        finrank ℂ (roundedLine A (multipleFiberCorrection f.holomorphic f.surjective) k).sections :=
  f.exists_canonical_formula hm

example :
    ∃ R : LineCocycle ℂ B B,
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage f.holomorphic) ∧
      structureEulerChar E X = -R.degree ∧
      R.homCanonical.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      ∃ (φ : R.homCanonical.moduleSheaf ≅ (holomorphicPushforward f.holomorphic).obj (canonicalLine E X).moduleSheaf)
        (ψ : ((R.homCanonical.pullback f.holomorphic).tensor (multipleFiberLine f.holomorphic f.surjective)).Iso (canonicalLine E X)),
        ψ.toHomLine.sectionsEquiv (multipleFiberSection f.holomorphic f.surjective) = evaluationHom f.holomorphic φ.hom ∧
        (∀ b, HasProportionalFiberAt f.holomorphic (evaluationHom f.holomorphic φ.hom) b
          (multipleFiberCorrection f.holomorphic f.surjective b)) ∧
        ∀ k : ℕ, Nonempty ((roundedLine R.homCanonical (multipleFiberCorrection f.holomorphic f.surjective) k).moduleSheaf ≅
          (holomorphicPushforward f.holomorphic).obj ((canonicalLine E X).power k).moduleSheaf) ∧
          plurigenus E X k =
            finrank ℂ (roundedLine R.homCanonical (multipleFiberCorrection f.holomorphic f.surjective) k).sections :=
  f.exists_elliptic_dual_formula hm

end Dual

section RawDual

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  [T2Space B] [CompactSpace B] [ConnectedSpace B] [Nontrivial B] {p : X → B}
  (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (e : E ≃ₗ[ℂ] ℂ × ℂ) (c : B)
  (hd : ∀ x, p x = c → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
  (hc : IsConnected (p ⁻¹' {c})) (hg : (regularFiberAtlas e hp c hd).genus = 1)
  (hm : IsRelativelyMinimal E p)

-- The version with a specified regular fiber still gives the original conclusion.
example :
    ∃ (hs : Surjective p) (R : LineCocycle ℂ B B),
      Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) ∧
      structureEulerChar E X = -R.degree ∧
      let A := R.homLine (canonicalLine ℂ B)
      A.degree = 2 * (curveGenus B : ℤ) - 2 + structureEulerChar E X ∧
      ∃ (φ : A.moduleSheaf ≅ (holomorphicPushforward hp).obj (canonicalLine E X).moduleSheaf)
        (ψ : ((A.pullback hp).tensor (multipleFiberLine hp hs)).Iso (canonicalLine E X)),
        ψ.toHomLine.sectionsEquiv (multipleFiberSection hp hs) = evaluationHom hp φ.hom ∧
        (∀ b, HasProportionalFiberAt hp (evaluationHom hp φ.hom) b
          (multipleFiberCorrection hp hs b)) ∧
        ∀ k : ℕ, Nonempty ((roundedLine A (multipleFiberCorrection hp hs) k).moduleSheaf ≅
          (holomorphicPushforward hp).obj ((canonicalLine E X).power k).moduleSheaf) ∧
          plurigenus E X k =
            finrank ℂ (roundedLine A (multipleFiberCorrection hp hs) k).sections :=
  LineCocycle.exists_elliptic_dual_formula hp (by simpa [finrank_prod] using e.finrank_eq) c hd hc hg hm

end RawDual

section RegularFiberEulerWithoutFiniteDimensional

variable {E M : Type} {B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
  [TopologicalSpace B] [T1Space B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]

example {r : ℕ} (hd : finrank ℂ E = r + 2) {p : M → B}
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hy : ∀ x, p x = b → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber M 2 = 0) : topologicalEulerChar ↥(p ⁻¹' {b}) = 0 :=
  regularFiber_topologicalEulerChar_eq_zero hd hp b hy hb

end RegularFiberEulerWithoutFiniteDimensional

section Stage1fApplications

open Function LineCocycle
open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X]

example {g : ℕ} (h : IsRuledSurface E X g) : IsRationalSurface E X ↔ g = 0 :=
  h.isRationalSurface_iff_genus_zero

section SphereBundle
variable [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}
example (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (hg : curveGenus B = 0) :
    IsRationalSurface E X := h.isRationalSurface_of_genus_zero hg
end SphereBundle

section KodairaPair
variable [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
example (M : MinimalModel E X) :
    (IsPrimaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 3) ∧
    (IsSecondaryKodairaSurface E M.Space ↔ kodairaDimension E X = 0 ∧ firstBettiNumber X = 1) :=
  ⟨M.isPrimaryKodairaSurface_iff, M.isSecondaryKodairaSurface_iff⟩
end KodairaPair

section TwelfthPower
variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [PreconnectedSpace X]
  {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}
example (f : IsEllipticFibration E p) (hm : IsRelativelyMinimal E p) (hb : curveGenus B = 0) :
    (kodairaDimension E X = 0 ↔ ((canonicalLine E X).power 12).IsTrivial) ∧
    (kodairaDimension E X = ⊥ ↔ plurigenus E X 12 = 0) ∧
    (kodairaDimension E X = 1 ↔ ∃ g ∈ canonicalPower E X 12, g ≠ 0 ∧ ∃ x, g x = 0) :=
  ⟨f.kodairaDimension_eq_zero_iff_twelfth_power hm hb,
    f.kodairaDimension_eq_bot_iff_plurigenus_twelve hm hb,
    f.kodairaDimension_eq_one_iff_twelfth_vanishing hm hb⟩
end TwelfthPower

end Stage1fApplications

section Stage2aEulerApplications

open Module TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]

example (h : IsClassVII E X) :
    topologicalEulerChar X = (bettiNumber X 2).toNat ∧ 0 ≤ topologicalEulerChar X ∧
      (topologicalEulerChar X = 0 ↔ bettiNumber X 2 = 0) :=
  ⟨h.eulerChar_eq_secondBetti, h.eulerChar_nonneg, h.eulerChar_eq_zero_iff⟩

example [T2Space X] [CompactSpace X] [FiniteDimensional ℂ E] (d : finrank ℂ E = 2) :
    canonicalSquare X d = (canonicalLine E X).intersectionNumber d (canonicalLine E X) := rfl

example [T2Space X] [CompactSpace X] [ConnectedSpace X] (d : finrank ℂ E = 2) :
    topologicalEulerChar X = 2 - 2 * ((firstBettiNumber X).toNat : ℤ) +
      ((bettiNumber X 2).toNat : ℤ) := surface_eulerChar d

example [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [FiniteDimensional ℂ E] (d : finrank ℂ E = 2) :
    letI := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
    eulerChar X = 2 - 2 * ((firstBettiNumber X).toNat : ℤ) +
      ((bettiNumber X 2).toNat : ℤ) := by
  let := FiniteCWType.of_isManifold (I := 𝓘(ℝ,E)) X
  change eulerChar X = _
  rw [← topologicalEulerChar_eq_eulerChar X]
  exact surface_eulerChar d

example [T2Space X] [CompactSpace X] [ConnectedSpace X] (M : MinimalModel E X) :
    topologicalEulerChar X = topologicalEulerChar M.Space + M.steps ∧
      canonicalSquare X M.finrank + topologicalEulerChar X =
        canonicalSquare M.Space M.finrank + topologicalEulerChar M.Space :=
  ⟨M.eulerChar_eq, M.canonicalSquare_add_eulerChar⟩

end Stage2aEulerApplications

section RegularFiberDimensionTests

open scoped TauCeti.ComplexManifold
variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace X] [ChartedSpace E X]
  [IsManifold 𝓘(ℂ,E) ∞ X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [IsManifold 𝓘(ℂ) ∞ B] {p : X → B}

omit [FiniteDimensional ℂ E] in
example (d : finrank ℂ E = 2) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    EmbeddedAtlas ℂ E (p ⁻¹' {b}) := regularCurveFiberAtlas d hp b hd

omit [FiniteDimensional ℂ E] in
example (f : IsEllipticFibration E p) : IsEllipticFibration E p :=
  ⟨f.holomorphic, f.proper, f.nonempty, f.connected, f.dimension,
    fun b hd ↦ f.regularFiber_genus_eq_one b hd⟩

omit [FiniteDimensional ℂ E] in
example (f : IsEllipticFibration E p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    (regularCurveFiberAtlas f.dimension f.holomorphic b hd).genus = 1 :=
  f.regularFiber_genus_eq_one b hd

omit [FiniteDimensional ℂ E] in
example [T2Space X] [T2Space B] [PreconnectedSpace X] [PreconnectedSpace B]
    (d : finrank ℂ E = 2) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p)
    (b : B) (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularCurveFiberAtlas d hp b hd).genus = 1) :
    IsEllipticFibration E p := IsEllipticFibration.of_regularFiber hp hpr d b hd hc hg

example (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hpr : IsProperMap p) (hn : Nonempty B)
    (hc : ∀ b, IsConnected (p ⁻¹' {b})) (e : E ≃ₗ[ℂ] ℂ × ℂ)
    (hg : ∀ b (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)),
      (regularFiberAtlas e hp b hd).genus = 1) : IsEllipticFibration E p :=
  ⟨hp, hpr, hn, hc, (by simpa [finrank_prod] using e.finrank_eq), fun b hd ↦ hg b hd⟩

example [T2Space X] [CompactSpace X] [PreconnectedSpace X] [T2Space B] [CompactSpace B]
    [ConnectedSpace B] [Nontrivial B] (d : finrank ℂ E = 2)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hc : IsConnected (p ⁻¹' {b})) (hg : (regularCurveFiberAtlas d hp b hd).genus = 1)
    (hm : IsRelativelyMinimal E p) :
    ∃ R : LineCocycle ℂ B B, Nonempty (R.moduleSheaf ≅ holomorphicFirstDirectImage hp) := by
  obtain ⟨_,R,hR,_⟩ := LineCocycle.exists_elliptic_dual_formula hp d b hd hc hg hm
  exact ⟨R,hR⟩

omit [FiniteDimensional ℂ E] in
example {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (d : finrank ℂ E = 3) (hF : finrank ℂ F = 2)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) :
    EmbeddedAtlas F E (p ⁻¹' {b}) := regularSurfaceFiberAtlas d hF hp b hd

omit [FiniteDimensional ℂ E] in
example {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [T2Space X] [CompactSpace X] [T1Space B] (d : finrank ℂ E = 3)
    (hF : finrank ℂ F = 2) (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber X 2 = 0) :
    @RegularFiberSurfaceInvariants F ↥(p ⁻¹' {b}) _ _ (Module.finite_of_finrank_eq_succ hF) _
      (regularSurfaceFiberAtlas d hF hp b hd).chartedSpace
      (regularSurfaceFiberAtlas d hF hp b hd).isManifold _
      (paracompactSpace_fiber hp.continuous b) hF :=
  regularFiber_surface_invariants d hF hp b hd hb

example [T2Space X] [CompactSpace X] [T1Space B] (d : finrank ℂ E = 3)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (b : B)
    (hd : ∀ x, p x = b → Function.Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x))
    (hb : bettiNumber X 2 = 0) :
    let A := regularSurfaceFiberAtlas (F := ℂ × ℂ) d (by simp [finrank_prod]) hp b hd
    letI := A.chartedSpace
    letI := A.isManifold
    letI := paracompactSpace_fiber hp.continuous b
    IsMinimalSurface (ℂ × ℂ) ↥(p ⁻¹' {b}) := by
  have hF : finrank ℂ (ℂ × ℂ) = 2 := by simp [finrank_prod]
  let A := regularSurfaceFiberAtlas (F := ℂ × ℂ) d hF hp b hd
  let := A.chartedSpace
  let := A.isManifold
  let := paracompactSpace_fiber hp.continuous b
  exact (regularFiber_surface_invariants (F := ℂ × ℂ) d hF hp b hd hb).minimal

end RegularFiberDimensionTests

section EmptyRegularFiberTests

private def emptyFiberMap : ℂ × ℂ → ℂ := fun _ => 0
private theorem emptyFiberMap_smooth : ContMDiff 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) ∞ emptyFiberMap :=
  contMDiff_const
private theorem emptyFiberMap_regular (x : ℂ × ℂ) (hx : emptyFiberMap x = 1) :
    Function.Surjective (mfderiv 𝓘(ℂ, ℂ × ℂ) 𝓘(ℂ) emptyFiberMap x) := by
  simp [emptyFiberMap] at hx

example : EmbeddedAtlas ℂ (ℂ × ℂ) (emptyFiberMap ⁻¹' {1}) :=
  regularCurveFiberAtlas (by simp [finrank_prod]) emptyFiberMap_smooth 1 emptyFiberMap_regular

example : regularCurveFiberAtlas (by simp [finrank_prod]) emptyFiberMap_smooth 1
    emptyFiberMap_regular = regularFiberAtlas (LinearEquiv.refl ℂ (ℂ × ℂ))
      emptyFiberMap_smooth 1 emptyFiberMap_regular := rfl

end EmptyRegularFiberTests

section CurveImageWithoutConnectedBase

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} {S : Set X}

example (d : Module.finrank ℂ E = 2) (ha : algebraicDimension E X ≤ 1)
    (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p) (hs : Function.Surjective p)
    (hS : IsAnalyticHypersurface E S) : (p '' S).Finite :=
  finite_image_hypersurface_of_algebraicDimension_le_one d ha hp hs hS

end CurveImageWithoutConnectedBase

namespace SerreBundleEvaluationCoordinateExamples

open SerreDuality ANNSComparison HolomorphicModule
open ANNS.ChapterIII.ComplexGeometry HolBundle HolBundle.Presentation

section OldCoordinates
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n r q l : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M)) (hf : HasLocalFrames N r)
  (G : Fundamental.Metric (pure E M e)) (h : q + l = n)
  (v : closedDolbeaultForms (framedBundle E M e N hf).data 0 q)
  (w : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf).data).data n l)
example : serrePairing E M e N hf h (dolbeaultEquiv E M e N hf q (dolbeaultClass v))
    (dualDolbeaultEquiv E M e N hf l (dolbeaultClass w)) = serreFormIntegral G v w :=
  serrePairing_integral E M e N hf G h v w
example (z : Dolbeault.Dol (Line.trivial (coordinateAtlas E M e)).data n n) :
    canonicalTrace E M e (canonicalDolbeaultEquiv E M e n z) = dolbeaultTrace G z :=
  canonicalTrace_dolbeault E M e G z
end OldCoordinates

section CoordinateChange
variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [T2Space M] [CompactSpace M] {r s q l : ℕ}
  (N : SheafOfModules.{0} (holomorphicStructureSheaf E M))
  (hf : HasLocalFrames N r) (hf' : HasLocalFrames N s)
  (e : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ)) (G : Fundamental.Metric (pure E M e))
  (v : bundleDolbeaultCycles E M N hf 0 q)
  (w : dualBundleDolbeaultCycles E M N hf (Module.finrank ℂ E) l)
  (v' : closedDolbeaultForms (framedBundle E M e N hf').data 0 q)
  (w' : closedDolbeaultForms (Dual.bundle (framedBundle E M e N hf').data).data
    (Module.finrank ℂ E) l)
  (hv : dolbeaultEquiv E M (modelCoordinates E) N hf q (dolbeaultClass v) =
    dolbeaultEquiv E M e N hf' q (dolbeaultClass v'))
  (hw : dualDolbeaultEquiv E M (modelCoordinates E) N hf l (dolbeaultClass w) =
    dualDolbeaultEquiv E M e N hf' l (dolbeaultClass w'))
example : LinearMap.det ((modelCoordinates E).toContinuousLinearMap ∘L e.symm.toContinuousLinearMap).toLinearMap *
    serreFormIntegral G v' w' = bundleSerreIntegral E M N hf v w :=
  bundleSerreIntegral_change_coordinates E M N hf hf' e G v w v' w' hv hw
example (z : dualBundleDolbeaultCohomology E M N hf (Module.finrank ℂ E) l) :
    (dualBundleDolbeaultCoordinatesEquiv E M N hf hf' e l).symm
      (dualBundleDolbeaultCoordinatesEquiv E M N hf hf' e l z) = z :=
  (dualBundleDolbeaultCoordinatesEquiv E M N hf hf' e l).symm_apply_apply z
end CoordinateChange

end SerreBundleEvaluationCoordinateExamples

end ComplexGeometry.Tests

section IntegralChernClient

open CategoryTheory ComplexGeometry ComplexGeometry.Singular
open scoped Manifold ContDiff
variable {E F ι : Type*} {M N : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [ParacompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace N] [ChartedSpace F N]
  [T2Space N] [ParacompactSpace N] (L : LineCocycle E M ι) {f : N → M}
  (hf : ContMDiff 𝓘(ℂ,F) 𝓘(ℂ,E) ∞ f)
example : integralEvaluationEquiv N 2 (L.pullback hf).firstChernLift =
    TopCat.singularCohomologyMap (TopCat.ofHom (⟨f, hf.continuous⟩ : C(N, M))) 2
      (integralEvaluationEquiv M 2 L.firstChernLift) := by
  have h := congrArg (integralEvaluationEquiv N 2) (L.firstChernLift_pullback hf)
  exact h.trans (integralEvaluationEquiv_pullback 2 ⟨f, hf.continuous⟩ L.firstChernLift)
example (z : IntegralHomology M 2) :
    (((TopCat.of M).singularKronecker ℤ 2 (integralEvaluationEquiv M 2 L.firstChernLift)).hom z).down =
      ANNS.AlgebraicTopology.evalSingular M ℤ 2 L.firstChern z := by
  rw [singularKronecker_integralEvaluationEquiv]
  exact L.kronecker_firstChernLift z

end IntegralChernClient

section RealDeRhamClassExamples

open ComplexGeometry TauCeti
open scoped Manifold ContDiff TauCeti.ComplexManifold
universe u3f2 v3f2
variable (E : Type u3f2) (X : Type v3f2) [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) 2 X] (k : ℕ)
example : Function.Surjective (realDeRhamClass E X k) := realDeRhamClass_surjective E X k
example {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace M]
    [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) 2 M] (σ : closedForms 𝓘(ℝ, F) M k) :
    realDeRhamClassOfModel 𝓘(ℝ, F) M k σ = 0 ↔ σ.val ∈ exactForms 𝓘(ℝ, F) M k :=
  realDeRhamClassOfModel_eq_zero_iff 𝓘(ℝ, F) M k σ
example (σ τ : closedForms 𝓘(ℝ, E) X k) :
    realDeRhamClass E X k σ = realDeRhamClass E X k τ ↔
      σ.val - τ.val ∈ exactForms 𝓘(ℝ, E) X k := realDeRhamClass_eq_iff E X k σ τ

end RealDeRhamClassExamples

section RealIntersectionConversionExamples

open CategoryTheory ComplexGeometry ComplexGeometry.Singular TauCeti
open scoped Manifold ContDiff MonoidalCategory TensorProduct TauCeti.ComplexManifold
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] (hE : Module.finrank ℂ E = 2)
variable (a b : IntegralCohomology X 2) (r s : ℝ)
example : surfaceRealIntersectionForm X hE
    (toRealValues X 2 r (integralEvaluationEquiv X 2 a))
    (toRealValues X 2 s (integralEvaluationEquiv X 2 b)) =
    r * s * (surfaceIntersectionForm X hE (integralEvaluationEquiv X 2 a)
      (integralEvaluationEquiv X 2 b) : ℝ) :=
  realIntersectionForm_toRealValues _ _ _ _ _ _
example : surfaceRealIntersectionForm X hE
    (toRealValues X 2 1 (integralEvaluationEquiv X 2 a))
    (toRealValues X 2 1 (integralEvaluationEquiv X 2 b)) =
    (surfaceIntersectionForm X hE (integralEvaluationEquiv X 2 a)
      (integralEvaluationEquiv X 2 b) : ℝ) := by
  have h := realIntersectionForm_toRealValues
    (complexFundamentalOrientation X (r := 1) hE) (real_dimension_of_complex (r := 1) hE)
    (integralEvaluationEquiv X 2 a) (integralEvaluationEquiv X 2 b) 1 1
  rw [one_mul, one_mul] at h
  exact h
section Cup
variable (p q n : ℕ) (h : p + q = n) (α : IntegralCohomology X p) (β : IntegralCohomology X q)
example := cup_toRealValues X p q n h (integralEvaluationEquiv X p α)
  (integralEvaluationEquiv X q β) r s
example := cup_toRealValues X p q n h (integralEvaluationEquiv X p α)
  (integralEvaluationEquiv X q β) 1 1
end Cup

end RealIntersectionConversionExamples

section SurfaceProductExamples

open ComplexGeometry ComplexGeometry.Singular TauCeti SurfaceAnalysis.Pointwise
open scoped Manifold ContDiff TauCeti.ComplexManifold
universe u3f2 v3f2
variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] [T2Space X]
  [CompactSpace X] (hE : Module.finrank ℂ E = 2)
variable {ι : Type u3f2} {κ : Type v3f2} (L : LineCocycle E X ι) (K : LineCocycle E X κ)
example : (L.tensor K).intersectionNumber hE L =
    L.intersectionNumber hE L + K.intersectionNumber hE L :=
  L.intersectionNumber_tensor_left hE K L
example {s : L.sections} {t : K.sections}
    (hs : Dense {x | s.val x ≠ 0}) (hf : (LineCocycle.commonZeros s t).Finite) :
    L.intersectionNumber hE K = ∑ y ∈ hf.toFinset, (LineCocycle.localIntersection s t y : ℤ) :=
  LineCocycle.intersectionNumber_eq_sum_commonZeros hE hs hf
example [ConnectedSpace X] (a b : deRhamCohomology 𝓘(ℝ,E) X 2)
    (ha : ∀ c, deRhamPeriodEquiv E X 2 a c = (L.chernPeriods c : ℝ))
    (hb : ∀ c, deRhamPeriodEquiv E X 2 b c = (K.chernPeriods c : ℝ)) :
    deRhamPeriodEquiv E X 4 (deRhamProduct 𝓘(ℝ,E) X 2 2 a b) (surfaceFundamentalClass X hE) =
      L.intersectionNumber hE K := period_product_eq_intersectionNumber hE L K a b ha hb
example [ConnectedSpace X] (σ τ : closedForms 𝓘(ℝ,E) X 2) :
    deRhamIntersectionForm X hE (deRhamCohomology.mk 𝓘(ℝ,E) 2 σ)
      (deRhamCohomology.mk 𝓘(ℝ,E) 2 τ) = integrated X hE σ.val τ.val := by
  change deRhamIntersectionForm X hE (realDeRhamClass E X 2 σ)
    (realDeRhamClass E X 2 τ) = _
  exact deRhamIntersectionForm_realDeRhamClass hE σ τ

example [ConnectedSpace X] (σ : closedForms 𝓘(ℝ,E) X 4) :
    deRhamPeriodEquiv E X 4 (deRhamCohomology.mk 𝓘(ℝ,E) 4 σ) (surfaceFundamentalClass X hE) =
      integralTopForm (surfaceOrientation E X hE) σ.val.val := by
  change deRhamPeriodEquiv E X 4 (realDeRhamClass E X 4 σ) (surfaceFundamentalClass X hE) = _
  exact deRhamPeriod_surfaceFundamentalClass hE σ
example [ConnectedSpace X] (σ τ : closedForms 𝓘(ℝ,E) X 2) :
    surfaceRealIntersectionForm X hE
      (deRhamRestriction E 2 (deRhamCohomology.mk 𝓘(ℝ,E) 2 σ))
      (deRhamRestriction E 2 (deRhamCohomology.mk 𝓘(ℝ,E) 2 τ)) =
      integrated X hE σ.val τ.val := by
  change surfaceRealIntersectionForm X hE (deRhamRestriction E 2 (realDeRhamClass E X 2 σ))
    (deRhamRestriction E 2 (realDeRhamClass E X 2 τ)) = _
  exact surfaceRealIntersectionForm_eq_integrated hE σ τ
section Curve
open CurveOrientation
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  [T2Space B] [CompactSpace B] [ConnectedSpace B]
example (σ : closedForms 𝓘(ℝ,ℂ) B 2) :
    deRhamPeriodEquiv ℂ B 2 (deRhamCohomology.mk 𝓘(ℝ,ℂ) 2 σ) (curveFundamentalClass B) =
      integralTopForm (realOrientation B) σ.val.val := by
  change deRhamPeriodEquiv ℂ B 2 (realDeRhamClass ℂ B 2 σ) (curveFundamentalClass B) = _
  exact deRhamPeriod_curveFundamentalClass σ
end Curve

end SurfaceProductExamples
