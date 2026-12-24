import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPatchUniqueness.Unique

/-! The SAME original trace fixes the surviving port, every finite other
child and the entire infinite suffix. No extra offspring-law premise occurs. -/
noncomputable section
namespace WP.V5.Brownian.BC.RootPatchUniqueness
open Common VertexRoot CyclicReroot P0RootProposal
open WP.V5.Brownian.BC.Geometry

/-- Every coordinate, survivor and complete child in the native P0 support
relation is uniquely forced by the original actual Code. -/
theorem represented_completeSeed_unique (w : Spine 0) (d e : RootInfiniteSeed)
    (hd : RootRepresents w d) (he : RootRepresents w e) : d=e := by
  have hseed := represented_rootBlobSeed_unique w d e hd he
  rcases d with ⟨p,x,I,f,s⟩
  rcases e with ⟨q,y,J,g,t⟩
  have hp : p=q := (Sigma.mk.inj hseed).1
  subst q
  have hx : x=y := eq_of_heq (Sigma.mk.inj hseed).2
  subst y
  have hD := hd.2.2.2.2.2
  have hE := he.2.2.2.2.2
  have hI : I=J := by
    by_contra hn
    obtain ⟨a,L,ha,_,hDa⟩ := hD I
    obtain ⟨b,K,hb,_,hEa⟩ := hE I
    have hab : a=b := Option.some.inj (ha.symm.trans hb)
    subst b
    simp only at hDa
    simp only [dite_eq_right hn] at hEa
    obtain ⟨m,hm,_⟩ := hDa
    obtain ⟨T,hT,_⟩ := hEa
    have hbad := congrArg Prod.fst (Option.some.inj (hm.symm.trans hT))
    cases hbad
  subst J
  have hfg : f=g := by
    funext j
    obtain ⟨a,L,ha,_,hDa⟩ := hD j.val
    obtain ⟨b,K,hb,_,hEa⟩ := hE j.val
    have hab : a=b := Option.some.inj (ha.symm.trans hb)
    subst b
    simp only [dite_eq_right j.property] at hDa hEa
    obtain ⟨T,hT,hf⟩ := hDa
    obtain ⟨U,hU,hg⟩ := hEa
    have hTU : T=U := TraceState.finite.inj
      (congrArg Prod.fst (Option.some.inj (hT.symm.trans hU)))
    subst U
    exact hf.symm.trans hg
  subst g
  have hst : s=t := by
    obtain ⟨a,L,ha,_,hDa⟩ := hD I
    obtain ⟨b,K,hb,_,hEa⟩ := hE I
    have hab : a=b := Option.some.inj (ha.symm.trans hb)
    subst b
    simp only at hDa hEa
    obtain ⟨m,hm,hs⟩ := hDa
    obtain ⟨n,hn,ht⟩ := hEa
    have hmn : m=n := TraceState.spine.inj
      (congrArg Prod.fst (Option.some.inj (hm.symm.trans hn)))
    subst n
    apply Subtype.ext
    funext k
    exact (hs k).trans (ht k).symm
  subst t
  rfl

/-- A given original Code admits at most one complete supported root seed. -/
theorem represented_seed_fibre_subsingleton (w : Spine 0) :
    Subsingleton {d : RootInfiniteSeed // RootRepresents w d} :=
  ⟨fun d e => Subtype.ext (represented_completeSeed_unique w d.val e.val d.property e.property)⟩

end WP.V5.Brownian.BC.RootPatchUniqueness
