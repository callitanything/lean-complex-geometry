module

public import ComplexGeometry.Sheaf.Open.Restriction.OpenConnecting
public import ANNS.ChapterII.CompactOpenComparison
public import Oka.FiniteCohomology

/-!
# Flasque sheaves and the connecting morphism over an open subspace
-/

public section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage

open CategoryTheory.Limits CategoryTheory.Abelian
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} {T : ShortComplex (AbSheaf X)}
  (hT : T.ShortExact) (D : Opens X)

attribute [local instance] BaseMap.left BaseMap.right BaseMap.additive

theorem flasque_inv_open (F : AbSheaf X) (hf : TopCat.Sheaf.IsFlasque F) :
    TopCat.Sheaf.IsFlasque ((BaseMap.inv (Trace.incl (D : Set X))).obj F) := by
  let : TopCat.Sheaf.IsFlasque F := hf
  constructor
  intro V W i
  apply (AddCommGrpCat.epi_iff_surjective _).mpr
  intro t
  cases W with
  | op W =>
    obtain ⟨A, hA, he⟩ := Trace.extend (Z := (D : Set X)) (B := D)
      (U := W) (le_top.trans (Trace.top_le_tr (Set.Subset.refl (D : Set X))))
    subst W
    have hbij := FrechetCech.bijective_onSec F (Z := (D : Set X)) (D := A) hA
    obtain ⟨s, hs⟩ := hbij.2 t
    have hepi : Epi (F.obj.map (homOfLE (show A ≤ ⊤ from le_top)).op) := inferInstance
    obtain ⟨u, hu⟩ := (AddCommGrpCat.epi_iff_surjective _).mp hepi s
    let eV : unop V ≤ Trace.tr (D : Set X) ⊤ := le_top.trans
      (Trace.top_le_tr (Set.subset_univ _))
    refine ⟨res _ eV (Trace.onSec (D : Set X) F ⊤ u), ?_⟩
    change res F.obj (show A ≤ ⊤ from le_top) u = s at hu
    have hres := Trace.onSec_res (D : Set X) F (show A ≤ ⊤ from le_top) u
    rw [hu] at hres
    have htarget : res _ (show Trace.tr (D : Set X) A ≤ Trace.tr (D : Set X) ⊤ from
        i.unop.le.trans eV) (Trace.onSec (D : Set X) F ⊤ u) = t := by
      exact hres.symm.trans hs
    change res _ i.unop.le (res _ eV (Trace.onSec (D : Set X) F ⊤ u)) = t
    rw [res_res]
    exact htarget

theorem surjective_openConnecting_of_flasque (hf : TopCat.Sheaf.IsFlasque T.X₂) :
    Function.Surjective (openConnecting hT D) := by
  let : PreservesFiniteLimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.left _
  let : PreservesFiniteColimits (BaseMap.inv (Trace.incl (D : Set X))) := BaseMap.right _
  let : (BaseMap.inv (Trace.incl (D : Set X))).Additive := BaseMap.additive _
  let : (BaseMap.inv (Trace.incl (D : Set X))).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive _
  intro z
  let h : (T.map (BaseMap.inv (Trace.incl (D : Set X)))).ShortExact :=
    hT.map_of_exact (BaseMap.inv (Trace.incl (D : Set X)))
  have hzero := Oka.Cartan.flasque_acyclic 0 (flasque_inv_open D T.X₂ hf)
  obtain ⟨y, hy⟩ := Sheaf.H.longSequence_exact₁ h z (hzero.elim _ _) rfl
  obtain ⟨s, hs⟩ := (bijective_along_open D T.X₃).2 (BaseMap.atTop _ y)
  refine ⟨s, ?_⟩
  change connectingS h 0 ((BaseMap.atTop _).symm
    (along (Trace.incl (D : Set X)) T.X₃ (Trace.top_le_tr (Set.Subset.refl (D : Set X))) s)) = z
  rw [hs]
  have he := (BaseMap.atTop (T.map (BaseMap.inv (Trace.incl (D : Set X)))).X₃).symm_apply_apply y
  exact (congrArg (connectingS h 0) he).trans hy

end DirectImage

end ComplexGeometry
