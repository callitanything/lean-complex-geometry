module

public import ComplexGeometry.Topology.Cohomology.Cech.CupTransition
public import ComplexGeometry.Sheaf.Constant.Holomorphic.Basic

/-!
# The triangular transition attached to a rational Čech cocycle
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite ANNS.ChapterII
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison

/-- An extension of the trivial line by itself presented on an open cover
by adding a locally constant rational multiple of the second coordinate
to the first. The convention is from frame `j` to frame `i`. -/
structure RationalExtension (X ι : Type) [TopologicalSpace X] where
  domain : ι → Opens X
  cover : iSup domain = ⊤
  cocycle : A (GX (TopCat.of X) ℚ) domain 1
  closed : d (GX (TopCat.of X) ℚ) domain 1 cocycle = 0

namespace RationalExtension

variable {X ι : Type} [TopologicalSpace X] (T : RationalExtension X ι)

def indexAt (p : X) : ι :=
  (Opens.mem_iSup.mp (show p ∈ iSup T.domain by rw [T.cover]; trivial)).choose

theorem mem_domain (p : X) : p ∈ T.domain (T.indexAt p) :=
  (Opens.mem_iSup.mp (show p ∈ iSup T.domain by rw [T.cover]; trivial)).choose_spec

/-- The upper right entry of the matrix sending column `j` to column `i`. -/
def entry (i j : ι) (p : X) : ℂ :=
  (Transition.value (X := TopCat.of X) T.cocycle i j p : ℚ)

variable {i j k : ι} {p : X}

theorem entry_add (hi : p ∈ T.domain i) (hj : p ∈ T.domain j) (hk : p ∈ T.domain k) :
    T.entry i j p + T.entry j k p = T.entry i k p := by
  simp only [entry, ← Rat.cast_add, Transition.value_add (X := TopCat.of X) T.cocycle T.closed i j k p hi hj hk]

theorem entry_self (hi : p ∈ T.domain i) : T.entry i i p = 0 :=
  add_left_cancel ((T.entry_add hi hi hi).trans (add_zero _).symm)

theorem entry_swap (hi : p ∈ T.domain i) (hj : p ∈ T.domain j) :
    T.entry j i p = -T.entry i j p :=
  eq_neg_of_add_eq_zero_right ((T.entry_add hi hj hi).trans (T.entry_self hi))

theorem contMDiffAt_entry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [ChartedSpace E X] (hi : p ∈ T.domain i) (hj : p ∈ T.domain j) :
    ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (T.entry i j) p := by
  let U := T.domain i ⊓ T.domain j
  have h : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ (T.entry i j ∘ (Subtype.val : U → X)) :=
    contMDiff_of_locallyConstant E U (Transition.value_local (X := TopCat.of X) T.cocycle i j)
      (Rat.castHom ℂ).toAddMonoidHom
  exact contMDiffAt_subtype_iff.mp (h ⟨p,hi,hj⟩)

end RationalExtension

end ComplexGeometry
