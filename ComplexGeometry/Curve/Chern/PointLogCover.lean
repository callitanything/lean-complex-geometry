module

public import ComplexGeometry.Curve.Point.Divisor
public import ComplexGeometry.LineBundle.Continuous.ContinuousCocycle
public import ANNS.ChapterI.LineCommon

/-!
# Local logarithms for the transition functions of a point divisor

In the central chart the coefficient of the canonical section is the
centered parameter. The other coefficients are one. The logarithms use
the exponential with period one, with the first index denoting the target.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.CurveDivisor

open ANNS.LineClass
open scoped Classical

variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [T2Space B]
  [IsManifold 𝓘(ℂ) ∞ B]

/-- A refinement on which each transition to the central chart has a logarithm. -/
structure PointLogCover (b : B) where
  U : B → Opens B
  mem : ∀ i, i ∈ U i
  le : ∀ i, U i ≤ domain (point b) i
  branch : B → B → ℂ
  center : branch b = 0
  continuousOn : ∀ i, ContinuousOn (branch i) (U i)
  exp : ∀ i, i ≠ b → ∀ x ∈ U b, x ∈ U i → (Exp (branch i x)).val = curveParameter b x

namespace PointLogCover

theorem exists_le [RegularSpace B] (b : B) {V : Set B} (hV : V ∈ 𝓝 b) :
    ∃ c : PointLogCover b, (c.U b : Set B) ⊆ V := by
  have hN : V ∩ (domain (point b) b : Set B) ∈ 𝓝 b :=
    inter_mem hV ((domain (point b) b).isOpen.mem_nhds (mem_domain (point b) b))
  obtain ⟨W, ⟨hbW, hWo⟩, hW⟩ := (hasBasis_opens_closure b).mem_iff.mp hN
  have hlocal (i : B) : ∃ (U : Opens B) (d : B → ℂ),
      i ∈ U ∧ U ≤ domain (point b) i ∧ ContinuousOn d U ∧
      (i = b → (U : Set B) = W ∧ d = 0) ∧
      (i ≠ b → ∀ x ∈ W, x ∈ U → (Exp (d x)).val = curveParameter b x) := by
    by_cases hib : i = b
    · subst i
      refine ⟨⟨W, hWo⟩, 0, hbW, ?_, continuousOn_const, ?_, ?_⟩
      · intro x hx
        exact (hW (subset_closure hx)).2
      · intro _
        exact ⟨rfl, rfl⟩
      · intro h
        exact (h rfl).elim
    · by_cases hiW : i ∈ closure W
      · let O : Set B := (domain (point b) b : Set B) ∩ {b}ᶜ ∩ (domain (point b) i : Set B)
        have hOo : IsOpen O := ((domain (point b) b).isOpen.inter isClosed_singleton.isOpen_compl).inter
          (domain (point b) i).isOpen
        have hiO : i ∈ O := ⟨⟨(hW hiW).2, by simpa using hib⟩, mem_domain (point b) i⟩
        have hp : ContinuousOn (curveParameter b) O :=
          (contMDiffOn_curveParameter b).continuousOn.mono (fun x hx ↦ hx.1.1.1)
        have hn : ∀ x ∈ O, curveParameter b x ≠ 0 := by
          intro x hx
          exact (curveParameter_eq_zero_iff hx.1.1.1).not.mpr (by simpa using hx.1.2)
        obtain ⟨T, d, hTo, hiT, hTO, hd, hex⟩ :=
          local_log hOo (LineCocycle.continuousOn_asUnit hp hn) i hiO
        refine ⟨⟨T, hTo⟩, d, hiT, ?_, hd, ?_, ?_⟩
        · intro x hx
          exact (hTO hx).2
        · intro h
          exact (hib h).elim
        · intro _ x hxW hxT
          have he := congrArg Units.val (hex x hxT)
          simpa only [Function.comp_apply, LineCocycle.asUnit_val (hn x (hTO hxT))] using he
      · let T : Set B := (domain (point b) i : Set B) ∩ (closure W)ᶜ
        have hTo : IsOpen T := (domain (point b) i).isOpen.inter isClosed_closure.isOpen_compl
        have hiT : i ∈ T := ⟨mem_domain (point b) i, hiW⟩
        refine ⟨⟨T, hTo⟩, 0, hiT, ?_, continuousOn_const, ?_, ?_⟩
        · intro x hx
          exact hx.1
        · intro h
          exact (hib h).elim
        · intro _ x hxW hxT
          exact (hxT.2 (subset_closure hxW)).elim
  choose U d hmem hle hcont hcenter hex using hlocal
  refine ⟨⟨U, hmem, hle, d, ?_, hcont, ?_⟩, ?_⟩
  · exact (hcenter b rfl).2
  · intro i hi x hxb hxi
    have hU : (U b : Set B) = W := (hcenter b rfl).1
    exact hex i hi x (hU ▸ hxb) hxi
  · intro x hx
    have hU : (U b : Set B) = W := (hcenter b rfl).1
    exact (hW (subset_closure (hU ▸ hx))).1

variable {b : B} (c : PointLogCover b)

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem iSup_eq_top : iSup c.U = ⊤ := by
  apply top_unique
  intro x hx
  exact Opens.mem_iSup.mpr ⟨x, c.mem x⟩

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem ne_center {i x : B} (hi : i ≠ b) (hx : x ∈ c.U i) : x ≠ b := by
  intro hxb
  subst x
  have h := eq_zero_of_mem_domain (point b) (c.le i hx) (Ne.symm hi)
  simp [point, Function.locallyFinsuppWithin.single_apply] at h

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem parameter_ne_zero {x : B} (hx : x ∈ c.U b) (hne : x ≠ b) :
    curveParameter b x ≠ 0 := by
  exact (curveParameter_eq_zero_iff ((c.le b hx).1)).not.mpr hne

/-- The normalized logarithm of the transition from frame `j` to frame `i`. -/
def transitionLog (i j x : B) : ℂ :=
  if i = b then c.branch j x else if j = b then -c.branch i x else 0

omit [T2Space B] [IsManifold 𝓘(ℂ) ∞ B] in
theorem continuousOn_transitionLog (i j : B) :
    ContinuousOn (c.transitionLog i j) (↑(c.U i) ∩ ↑(c.U j)) := by
  change ContinuousOn (fun x ↦ if i = b then c.branch j x else if j = b then -c.branch i x else 0) _
  by_cases hi : i = b
  · subst i
    by_cases hj : j = b
    · subst j
      simpa [c.center] using (continuousOn_const : ContinuousOn (fun _ : B ↦ (0 : ℂ)) _)
    · simpa using (c.continuousOn j).mono (inter_subset_right : (↑(c.U b) : Set B) ∩ (↑(c.U j) : Set B) ⊆ (↑(c.U j) : Set B))
  · by_cases hj : j = b
    · subst j
      simpa [hi] using ((c.continuousOn i).neg.mono (inter_subset_left : (↑(c.U i) : Set B) ∩ (↑(c.U b) : Set B) ⊆ (↑(c.U i) : Set B)))
    · simpa [hi, hj] using (continuousOn_const : ContinuousOn (fun _ : B ↦ (0 : ℂ)) _)

omit [T2Space B] in
theorem exp_transitionLog {i j x : B} (hi : x ∈ c.U i) (hj : x ∈ c.U j) :
    Exp (c.transitionLog i j x) = (line (point b)).continuousCocycle.transition i j x := by
  apply Units.ext
  rw [(line (point b)).continuousCocycle_val (c.le i hi) (c.le j hj)]
  change (Exp (c.transitionLog i j x)).val = factor (point b) j i x
  by_cases hi0 : i = b
  · subst i
    by_cases hj0 : j = b
    · subst j
      simp [transitionLog, c.center, factor]
    · have hx : x ≠ b := c.ne_center hj0 hj
      have hpoint : point b j = 0 := by
        simp [point, Function.locallyFinsuppWithin.single_apply, hj0]
      have he := c.exp j hj0 x hi hj
      simpa [transitionLog, hj0, factor, equation, hpoint, point,
        Function.locallyFinsuppWithin.single_apply] using he
  · by_cases hj0 : j = b
    · subst j
      have hx : x ≠ b := c.ne_center hi0 hi
      have hpoint : point b i = 0 := by
        simp [point, Function.locallyFinsuppWithin.single_apply, hi0]
      have he := c.exp i hi0 x hj hi
      have hz := c.parameter_ne_zero hj hx
      have hexp : Exp (-c.branch i x) = (Exp (c.branch i x))⁻¹ := by
        simpa using (ANNS.LineClass.exp_sub 0 (c.branch i x))
      simp [transitionLog, hi0, Ne.symm hi0, hexp, factor, equation, point,
        Function.locallyFinsuppWithin.single_apply, he]
    · by_cases hij : i = j
      · subst j
        simp [transitionLog, hi0, factor]
      · have hiP : point b i = 0 := by simp [point, Function.locallyFinsuppWithin.single_apply, hi0]
        have hjP : point b j = 0 := by simp [point, Function.locallyFinsuppWithin.single_apply, hj0]
        simp [transitionLog, hi0, hj0, factor, equation, hiP, hjP]

end PointLogCover

end ComplexGeometry.CurveDivisor
