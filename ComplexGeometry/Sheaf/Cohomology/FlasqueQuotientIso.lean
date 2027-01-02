module

public import ComplexGeometry.Sheaf.Derived.Presentation.FirstComparison
import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotientEpi
import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotientMono
public import ComplexGeometry.Sheaf.Constant.Restriction.ConstantDirectImage
public import ComplexGeometry.Sheaf.Derived.Presentation.FirstQuotient
public import Mathlib.Topology.Sheaves.Flasque

/-!
# The first derived direct image via any flasque presentation
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace
open ANNS.ChapterII.OrderedCech ANNS.ChapterII.OrderedCech.Comparison
open scoped Topology
open ANNS.ChapterII.OrderedCech.Comparison.Along
open ANNS.ChapterII.OrderedCech.TopologicalComparison
open ANNS.AlgebraicTopology

namespace ComplexGeometry

namespace DirectImage.FirstQuotient

variable {X B : Type} [TopologicalSpace X] [TopologicalSpace B] {p : C(X, B)}
  {T : ShortComplex (AbSheaf (TopCat.of X))}

attribute [local instance] push_leftExact push_additive enough has_ext

variable (q : FirstQuotient (BaseMap.push (TopCat.ofHom p)) T)
  (hT : T.ShortExact) (J : InjectiveResolution T.X₁) (hf : TopCat.Sheaf.IsFlasque T.X₂)

include hf in
theorem isIso_firstComparison :
    IsIso (map q (derived J (BaseMap.push (TopCat.ofHom p))) (firstComparison hT J (𝟙 _))) := by
  let u := firstComparison hT J (𝟙 T.X₁)
  let : IsIso u.τ₁ := by
    change IsIso (firstComparison hT J (𝟙 T.X₁)).τ₁
    rw [firstComparison_τ₁]
    exact IsIso.id T.X₁
  let : Mono (map q (derived J (BaseMap.push (TopCat.ofHom p))) u) :=
    map_mono q _ u hT (firstSyzygyRow_shortExact J)
  let : Epi (map q (derived J (BaseMap.push (TopCat.ofHom p))) u) :=
    map_epi q _ u hT (firstSyzygyRow_shortExact J) hf
  exact isIso_of_mono_of_epi _

def derivedIso :
    q.obj ≅ ((BaseMap.push (TopCat.ofHom p)).rightDerived 1).obj T.X₁ :=
  @asIso _ _ _ _ (map q (derived J (BaseMap.push (TopCat.ofHom p))) (firstComparison hT J (𝟙 _)))
    (q.isIso_firstComparison hT J hf)

theorem π_derivedIso_hom :
    q.π ≫ (q.derivedIso hT J hf).hom =
      (BaseMap.push (TopCat.ofHom p)).map (firstComparison hT J (𝟙 _)).τ₃ ≫
        firstProjection J (BaseMap.push (TopCat.ofHom p)) := by
  exact π_map q (derived J (BaseMap.push (TopCat.ofHom p))) (firstComparison hT J (𝟙 _))

end DirectImage.FirstQuotient

end ComplexGeometry
