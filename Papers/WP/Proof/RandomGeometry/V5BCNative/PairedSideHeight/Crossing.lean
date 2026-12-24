import Papers.WP.Proof.RandomGeometry.V5BCNative.PairedSideHeight.LoopBarrier
import Papers.WP.Proof.RandomGeometry.V5BCNative.RootForestGeometry.GlueNormal

/-! Literal real child cone. Every crossing of an actual graft glue is at
its ONE original incoming side, with no artificial leaf or decoder. -/
noncomputable section
namespace WP.V5.Brownian.BC.PairedSideHeight
open Common VertexRoot HeadBlob RootForestEdges RootForestGeometry
open WP.V5.Brownian.BC.Geometry CyclicReroot

def PortBelow (g : GraftedData) (p : BlackPort g.patch) (a : List Bool) (v : GraftVertex g) : Prop :=
  ∃ u : RealChildVertex (g.children p),v=Sum.inr ⟨p,u⟩ ∧ Below (g.children p) a u.val

lemma portBelow_root_false (g : GraftedData) (p : BlackPort g.patch) (a : List Bool)
    (i : InteriorIndex g.patch) : ¬PortBelow g p a (Sum.inl i) := by
  rintro ⟨u,he,_⟩
  cases he

lemma portBelow_first_false (g : GraftedData) (p r : BlackPort g.patch) (a : List Bool)
    (ha : a≠[]) : ¬PortBelow g p a (Sum.inr ⟨r,firstChildVertex g r⟩) := by
  rintro ⟨u,he,v,hu,hpre⟩
  have hr : r=p := congrArg Sigma.fst (Sum.inr.inj he)
  subst r
  have hv := sigma_mk_injective (β := fun q : BlackPort g.patch => RealChildVertex (g.children q)) (Sum.inr.inj he)
  cases hv
  have hv : v=[] := (Option.some.inj hu).symm
  subst v
  have hh := hpre.length_le
  exact ha (List.eq_nil_of_length_eq_zero (by simpa only [List.length_nil] using Nat.eq_zero_of_le_zero hh))

lemma actual_graft_paired_crossing (g : GraftedData) (p : BlackPort g.patch) (a : List Bool) (b : Bool)
    (u v : RealChildVertex (g.children p)) (hu : u.val.val=some a) (hv : v.val.val=some (a++[b]))
    (x y : GraftVertex g) (j k : Fin 3) (hp : graftPaired g x j y k)
    (hx : ¬PortBelow g p (a++[b]) x) (hy : PortBelow g p (a++[b]) y) :
    x=Sum.inr ⟨p,u⟩ ∧ y=Sum.inr ⟨p,v⟩ ∧ j=(if b then 2 else 1) ∧ k=0 := by
  rcases hp with ⟨i,l,rfl,rfl,hp⟩ | ⟨r,x,y,rfl,rfl,hp⟩ |
    ⟨r,i,rfl,rfl,hk,hp⟩ | ⟨r,i,rfl,rfl,hj,hp⟩
  · exact False.elim (portBelow_root_false g p _ l hy)
  · obtain ⟨z,he,hz⟩ := hy
    have hr : r=p := congrArg Sigma.fst (Sum.inr.inj he)
    subst r
    have hzy := sigma_mk_injective (β := fun q : BlackPort g.patch => RealChildVertex (g.children q)) (Sum.inr.inj he)
    cases hzy
    have hxN : ¬Below (g.children p) (a++[b]) x.val := fun h => hx ⟨x,rfl,h⟩
    obtain ⟨hxU,hyV,hj,hk⟩ := HeadBlob.paired_crossing (g.children p) a b u.val v.val hu hv x.val z.val j k hp hxN hz
    exact ⟨congrArg (fun z : RealChildVertex (g.children p) => (Sum.inr ⟨p,z⟩ : GraftVertex g)) (Subtype.ext hxU),
      congrArg (fun z : RealChildVertex (g.children p) => (Sum.inr ⟨p,z⟩ : GraftVertex g)) (Subtype.ext hyV),hj,hk⟩
  · exact False.elim (portBelow_first_false g p r (a++[b]) (by intro he;have hh := congrArg List.length he;simp at hh) hy)
  · exact False.elim (portBelow_root_false g p _ i hy)

lemma actual_glue_crossing_child_side (g : GraftedData) (p : BlackPort g.patch) (a : List Bool) (b : Bool)
    (u v : RealChildVertex (g.children p)) (hu : u.val.val=some a) (hv : v.val.val=some (a++[b]))
    (x y : GraftRawPoint g) (hp : graftedGluePair g x y ∨ graftedGluePair g y x)
    (hx : ¬PortBelow g p (a++[b]) x.1) (hy : PortBelow g p (a++[b]) y.1) :
    ∃ z : ℝ,y=(Sum.inr ⟨p,v⟩,triangleSide 0 z) := by
  rcases (symmetric_graft_glue_iff g x y).mp hp with
    ⟨v1,v2,j,k,z,hpair,rfl,rfl⟩ | ⟨v1,z,hl,rfl,rfl⟩ | ⟨v1,z,hl,rfl,rfl⟩
  · obtain ⟨_,he,_,rfl⟩ := actual_graft_paired_crossing g p a b u v hu hv v1 v2 j k hpair hx hy
    exact ⟨graftCentre g v1 j+graftCentre g v2 0-z,Prod.ext he rfl⟩
  · exact False.elim (hx hy)
  · exact False.elim (hx hy)

lemma chain_has_first_crossing (n : ℕ) (P : Fin (n+1) → Prop)
    (h0 : ¬P 0) (hn : P ⟨n,by omega⟩) :
    ∃ i : Fin n,¬P i.castSucc ∧ P i.succ := by
  induction n with
  | zero => exact False.elim (h0 hn)
  | succ n ih =>
    by_cases h1 : P 1
    · exact ⟨0,h0,h1⟩
    · obtain ⟨i,hi,hj⟩ := ih (fun i => P i.succ) h1 hn
      exact ⟨i.succ,hi,hj⟩

end WP.V5.Brownian.BC.PairedSideHeight
