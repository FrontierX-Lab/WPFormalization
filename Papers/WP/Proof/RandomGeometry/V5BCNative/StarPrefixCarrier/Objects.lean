import Papers.WP.Proof.RandomGeometry.V5BCNative.StarPrefixCarrier.ChildRegion

/-! Actual common star carrier for epsilon0 AND1. Same finite root patch,
mark, every non-surviving finite child; only active child code is replaced. -/
noncomputable section
namespace WP.V5.Brownian.BC.StarPrefixCarrier
open Common VertexRoot FirstCut HeadBlob
open WP.V5.Brownian.BC.Geometry

open Classical in
def childrenFamily (d : InfiniteStarSeed) (c : Code) (j : BlackPort d.1) : Code :=
  if h : j=d.2.2.1 then c else finiteChildCode (d.2.2.2.1 ⟨j,h⟩)

abbrev starData (d : InfiniteStarSeed) (c : Code) : GraftedData :=
  ⟨d.1,d.2.1.1,d.2.1.2,childrenFamily d c⟩

abbrev OtherIndex (d : InfiniteStarSeed) :=
  Σ j : OtherPort d.1 d.2.2.1,RealChildVertex (finiteChildCode (d.2.2.2.1 j))
abbrev Carrier (d : InfiniteStarSeed) (c : Code) (a : List Bool) :=
  InteriorIndex d.1 ⊕ (OtherIndex d ⊕ ChildRegion c a)

lemma starData_infinite (d : InfiniteStarSeed) : starData d (infiniteChildCode d.2.2.2.2)=infiniteGraftedData d := rfl

lemma childrenFamily_active (d : InfiniteStarSeed) (c : Code) : childrenFamily d c d.2.2.1=c := by
  classical
  simp only [childrenFamily,↓reduceDIte]

lemma childrenFamily_other (d : InfiniteStarSeed) (c : Code) (j : OtherPort d.1 d.2.2.1) :
    childrenFamily d c j.val=finiteChildCode (d.2.2.2.1 j) := by
  classical
  simp only [childrenFamily,dite_eq_right j.property]

open Classical in
def finiteSeed (d : InfiniteStarSeed) (t : FiniteTree) : FiniteForestSeed :=
  ⟨d.1,(d.2.1,fun j => if h : j=d.2.2.1 then t else d.2.2.2.1 ⟨j,h⟩)⟩

lemma starData_finite (d : InfiniteStarSeed) (t : FiniteTree) :
    starData d (finiteChildCode t)=finiteGraftedData (finiteSeed d t) := by
  classical
  apply congrArg (fun f : BlackPort d.1 → Code => (⟨d.1,d.2.1.1,d.2.1.2,f⟩ : GraftedData))
  funext j
  by_cases hj : j=d.2.2.1 <;> simp only [childrenFamily,finiteSeed,hj,↓reduceDIte]

def carrierEquiv (d : InfiniteStarSeed) (t : FiniteTree) (h : ℕ) (T : AngleTree)
    (ht : decode t.1 t.2=graftPrefix h (takePrefix h (halfSpineGeometry d.2.2.2.2).val) T) :
    Carrier d (finiteChildCode t) (spinePath (halfSpineGeometry d.2.2.2.2) h) ≃
      Carrier d (infiniteChildCode d.2.2.2.2) (spinePath (halfSpineGeometry d.2.2.2.2) h) :=
  Equiv.sumCongr (Equiv.refl _) (Equiv.sumCongr (Equiv.refl _)
    (childEquiv (halfSpineGeometry d.2.2.2.2) t h T ht))

end WP.V5.Brownian.BC.StarPrefixCarrier
