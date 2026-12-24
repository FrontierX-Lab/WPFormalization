import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixGeometry.Attach

/-! Exact inverse of the existing actual selected-child scanner. Both root
and child tags are needed; no conditional-law or geometric decoder field is
used. The original child array and every continuous root mark are restored. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPrefixGeometry
open Common VertexRoot StarFactor SelectedChildJoint SelectedChildTipExtension StarPrefixCarrier
open WP.V5.Brownian.BC.Geometry

lemma actual_joint_ports_restore (n : ℕ) (p : PatchShape) (ports : List (BlackPort p))
    (d : (Coordinates p.shape × PatchRootMark p) × FiniteChildren p)
    (C : CompleteDecoration) (t : FiniteTree) (w : Spine (Real.pi/2))
    (he : jointCodePorts n p ports d=Sum.inr (C,t)) :
    finiteSeed (attachSource C w) t=⟨p,d⟩ := by
  classical
  induction ports with
  | nil => cases he
  | cons I ports ih =>
    change (if n/2 < (d.2 I).1.numLeaves then Sum.inr (completeForPort p I d,d.2 I)
      else jointCodePorts n p ports d)=Sum.inr (C,t) at he
    by_cases hI : n/2 < (d.2 I).1.numLeaves
    · rw [ite_eq_left hI] at he
      obtain ⟨hC,ht⟩ := Prod.mk.inj (Sum.inr.inj he)
      rw [←hC,←ht]
      exact actual_restore_port p I d w
    · rw [ite_eq_right hI] at he
      exact ih he

lemma actual_joint_restore (n : ℕ) (d : FiniteForestSeed) (C : CompleteDecoration)
    (t : FiniteTree) (w : Spine (Real.pi/2))
    (he : jointCode n d=Sum.inr (C,t)) : finiteSeed (attachSource C w) t=d := by
  exact actual_joint_ports_restore n d.1 (Finset.univ : Finset (BlackPort d.1)).toList
    d.2 C t w he

lemma actual_joint_from_root_child (n : ℕ) (d : FiniteForestSeed) (C : CompleteDecoration)
    (t : FiniteTree) (hroot : completeCode n d=Sum.inr C)
    (hchild : selectedChildTag (jointCode n d)=Sum.inr t) :
    jointCode n d=Sum.inr (C,t) := by
  cases hj : jointCode n d with
  | inl u =>
    rw [hj] at hchild
    cases hchild
  | inr q =>
    have hf := jointCode_forget n d
    rw [hj] at hf
    change Sum.inr q.1=completeCode n d at hf
    have hC := Sum.inr.inj (hf.trans hroot)
    rw [hj] at hchild
    change Sum.inr q.2=Sum.inr t at hchild
    have ht := Sum.inr.inj hchild
    have hp : q=(C,t) := Prod.ext hC ht
    exact congrArg Sum.inr hp

lemma actual_restore_of_root_child (n : ℕ) (d : FiniteForestSeed) (C : CompleteDecoration)
    (t : FiniteTree) (w : Spine (Real.pi/2)) (hroot : completeCode n d=Sum.inr C)
    (hchild : selectedChildTag (jointCode n d)=Sum.inr t) :
    finiteSeed (attachSource C w) t=d :=
  actual_joint_restore n d C t w (actual_joint_from_root_child n d C t hroot hchild)

end WP.V5.Brownian.BC.RootPrefixGeometry
