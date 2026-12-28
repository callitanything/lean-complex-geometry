module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A cover of punctured vector space by slit domains
-/

public section

open Set Module

namespace ComplexGeometry

private theorem ray_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) :
    IsClosed (((fun t : ℝ ↦ t • v) '' Set.Ici 0)) := (isClosedMap_smul_left v) _ isClosed_Ici

private theorem ray_star {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {v : E}
    (hv : v ≠ 0) : StarConvex ℝ (-v) (((fun t : ℝ ↦ t • v) '' Set.Ici 0))ᶜ := by
  intro x hx a b ha hb hab hmem
  obtain ⟨t, ht, he⟩ := hmem
  change 0 ≤ t at ht
  change t • v = _ at he
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    subst b
    subst a
    have he' : (-1 : ℝ) • v = t • v := by simpa using he.symm
    have := smul_left_injective ℝ hv he'
    linarith
  · have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have he' : b • x = (t + a) • v := by
      calc
        b • x = a • v + (a • (-v) + b • x) := by simp
        _ = a • v + t • v := by rw [← he]
        _ = (t + a) • v := by rw [add_smul]; abel
    have hx' : x = ((t + a) / b) • v := by
      calc
        x = b⁻¹ • (b • x) := by simp [hb0]
        _ = ((t + a) / b) • v := by rw [he', smul_smul]; congr 1; field_simp
    exact hx ⟨(t + a) / b, div_nonneg (add_nonneg ht ha) (le_of_lt hbpos), hx'.symm⟩

/-- Delete two opposite rays, one in each chart. The double intersection
is a complement of real codimension at least two. -/
theorem exists_open_pair_punctured (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hd : 3 ≤ finrank ℝ E) :
    ∃ U V : Set {x : E // x ≠ 0}, IsOpen U ∧ IsOpen V ∧ IsSimplyConnected U ∧
      IsSimplyConnected V ∧ IsPathConnected (U ∩ V) ∧ U ∪ V = univ := by
  classical
  let : Nontrivial E := nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hzero (w : E) : (0 : E) ∈ ((fun t : ℝ ↦ t • w) '' Set.Ici 0) := ⟨0, by simp, by simp⟩
  let Q := {x : E // x ≠ 0}
  let U : Set Q := Subtype.val ⁻¹' (((fun t : ℝ ↦ t • v) '' Set.Ici 0))ᶜ
  let V : Set Q := Subtype.val ⁻¹' (((fun t : ℝ ↦ t • (-v)) '' Set.Ici 0))ᶜ
  have hsim (w : E) (hw : w ≠ 0) : IsSimplyConnected (Subtype.val ⁻¹' (((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ : Set Q) := by
    have hn : (-w) ∉ ((fun t : ℝ ↦ t • w) '' Set.Ici 0) := by
      rintro ⟨t, ht, he⟩
      change 0 ≤ t at ht
      change t • w = -w at he
      have he' : t = -1 := smul_left_injective ℝ hw (by simpa using he)
      linarith
    have hc : ContractibleSpace ((((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ : Set E) := (ray_star hw).contractibleSpace ⟨-w, hn⟩
    have hs : IsSimplyConnected ((((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ : Set E) := by
      let : ContractibleSpace ((((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ : Set E) := hc
      exact SimplyConnectedSpace.ofContractible _
    apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
    have he : (Subtype.val : Q → E) '' (Subtype.val ⁻¹' (((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ : Set Q) = (((fun t : ℝ ↦ t • w) '' Set.Ici 0))ᶜ := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact hz
      · intro hx
        have hx0 : x ≠ 0 := by
          intro hx0
          subst x
          exact hx (hzero w)
        exact ⟨⟨x, hx0⟩, hx, rfl⟩
    rwa [he]
  let T : Submodule ℝ E := ℝ ∙ v
  have hdim : 1 < finrank ℝ (E ⧸ T) := by
    have hsum := T.finrank_quotient_add_finrank
    have ht : finrank ℝ T = 1 := finrank_span_singleton hv
    omega
  have hpath : IsPathConnected ((T : Set E)ᶜ) :=
    isPathConnected_compl_of_one_lt_codim (Module.one_lt_rank_of_one_lt_finrank hdim)
  have hopenU : IsOpen U := (ray_closed v).isOpen_compl.preimage continuous_subtypeVal
  have hopenV : IsOpen V := (ray_closed (-v)).isOpen_compl.preimage continuous_subtypeVal
  refine ⟨U, V, hopenU, hopenV, hsim v hv, hsim (-v) (neg_ne_zero.mpr hv), ?_, ?_⟩
  · have hrays : ((fun t : ℝ ↦ t • v) '' Set.Ici 0) ∪ ((fun t : ℝ ↦ t • (-v)) '' Set.Ici 0) = (T : Set E) := by
      ext x
      constructor
      · rintro (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
        · exact Submodule.mem_span_singleton.mpr ⟨t, rfl⟩
        · apply Submodule.mem_span_singleton.mpr
          exact ⟨-t, by simp⟩
      · intro hx
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hx
        by_cases ht : 0 ≤ t
        · exact Or.inl ⟨t, ht, rfl⟩
        · right
          refine ⟨-t, neg_nonneg.mpr (le_of_not_ge ht), ?_⟩
          simp
    have he : (Subtype.val : Q → E) '' (U ∩ V) = (T : Set E)ᶜ := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩ hx
        have hx' : z.val ∈ ((fun t : ℝ ↦ t • v) '' Set.Ici 0) ∪ ((fun t : ℝ ↦ t • (-v)) '' Set.Ici 0) := hrays.symm ▸ hx
        rcases hx' with hx' | hx'
        · exact hz.1 hx'
        · exact hz.2 hx'
      · intro hx
        have hx0 : x ≠ 0 := by
          intro h
          subst x
          exact hx T.zero_mem
        refine ⟨⟨x, hx0⟩, ⟨?_, ?_⟩, rfl⟩
        · intro hx'
          exact hx (hrays ▸ Or.inl hx')
        · intro hx'
          exact hx (hrays ▸ Or.inr hx')
    have hind : Topology.IsInducing (Subtype.val : Q → E) := Topology.IsInducing.subtypeVal (t := {x : E | x ≠ 0})
    apply hind.isPathConnected_iff.mpr
    rwa [he]
  · apply Set.eq_univ_iff_forall.mpr
    intro x
    by_contra hx
    have hxv : x.val ∈ ((fun t : ℝ ↦ t • v) '' Set.Ici 0) := by
      by_contra hn
      exact hx (Or.inl hn)
    have hxn : x.val ∈ ((fun t : ℝ ↦ t • (-v)) '' Set.Ici 0) := by
      by_contra hn
      exact hx (Or.inr hn)
    obtain ⟨a, ha, hea⟩ := hxv
    obtain ⟨b, hb, heb⟩ := hxn
    change 0 ≤ a at ha
    change 0 ≤ b at hb
    change a • v = x.val at hea
    change b • (-v) = x.val at heb
    have hab : a = -b := smul_left_injective ℝ hv (by simpa using hea.trans heb.symm)
    have ha0 : a = 0 := by linarith
    apply x.property
    rw [← hea, ha0, zero_smul]

end ComplexGeometry
