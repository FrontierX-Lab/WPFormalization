import Papers.WP.Proof.Geometry.SimplePairMoments.Waist
import Papers.WP.Proof.RandomGeometry.GeneralPlanarStarWindowMoments
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTuplePartition

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical ENNReal Topology
universe u v w z
namespace WP.V5.Stage1.TwoPlanarCaps
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H) {g n : ℕ}

/-- All original cap cusp sizes through n, with exactly their stable
lower bounds. Overflow total allocations retain empty orbit fibers. -/
abbrev CapType (n : ℕ) := {kl : Fin (n+1)×Fin (n+1) // 2≤kl.1.val ∧ 2≤kl.2.val}

def capCounts (k : CapType n) : Fin 2→ℕ := ![k.val.1.val,k.val.2.val]
lemma capCounts_stable (k : CapType n) (i : Fin 2) : 2≤capCounts k i := by
  fin_cases i
  · exact k.property.1
  · exact k.property.2

/-- ACTUAL two-cap leading graph: the original pair lies in an original
orbit whose actual cut is the ordered canonical two-cap/genus-g star. -/
def Leading {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) : Prop :=
  ∃k : CapType n,∃o : GeneralPlanarStarOrbit T g n 2 (capCounts k),
    T.orbitMem o.val X (tuple H p)

/-- The finite enumeration is COMPLETE for every actual ordered two-cap
star, even when its cusp sizes are first presented as arbitrary naturals.
Both lower stability and upper cusp bounds are derived from original data. -/
theorem leading_iff_star (hg : 1≤g) {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L) :
    Leading H T p ↔ ∃k : Fin 2→ℕ,∃o : GeneralPlanarStarOrbit T g n 2 k,
      T.orbitMem o.val X (tuple H p) := by
  constructor
  · rintro ⟨k,o,ho⟩
    exact ⟨capCounts k,o,ho⟩
  · rintro ⟨k,o,ho⟩
    let f := generalPlanarOrbitLabel T o
    have hb (i : Fin 2) : k i≤n := by
      calc
        _ = (f.labelSet i).card := (f.labelSet_card i).symm
        _ ≤ n := by simpa using Finset.card_le_univ (f.labelSet i)
    have hk (i : Fin 2) : 2≤k i := by
      obtain ⟨S,hS,hSk⟩ := generalPlanarOrbit_curve_planar T hg k
        ⟨o.val,generalPlanarStarOrbit_typed T g n 2 k o⟩ X (tuple H p) ho i
      rw [←hSk]
      exact H.planar_stable _ S hS
    let k' : CapType n := ⟨(⟨k 0,Nat.lt_succ_of_le (hb 0)⟩,⟨k 1,Nat.lt_succ_of_le (hb 1)⟩),hk 0,hk 1⟩
    have he : capCounts k'=k := by funext i;fin_cases i <;> rfl
    refine ⟨k',?_⟩
    rw [he]
    exact ⟨o,ho⟩

lemma leading_disjoint {X : G.Moduli g n (fun _ => 0)} {L : ℝ} (p : Pair H X L)
    (h : Leading H T p) : Disjoint H T p := by
  obtain ⟨_k,o,ho⟩ := h
  exact ⟨(tuple_injective_iff H p).mp (T.orbit_injective o.val X _ ho),
    (tuple_disjoint_iff H T p).mp (T.orbit_disjoint o.val X _ ho)⟩

def weightedSum {M : Type*} [AddCommMonoid M] (X : G.Moduli g n (fun _ => 0))
    (L : ℝ) (F : (Fin 2→ℝ)→M) : M := selectedSum H X L (Leading H T) F

abbrev StarIndex (X : G.Moduli g n (fun _ => 0)) :=
  Σk : CapType n,Σo : GeneralPlanarStarOrbit T g n 2 (capCounts k),
    {γ : Fin 2→H.Primitive g n X // T.orbitMem o.val X γ}

abbrev ShortIndex (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :=
  {j : StarIndex H T X // ∀i,H.length (j.2.2.val i)≤L}

def shortToPair (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    {p : Pair H X L // Leading H T p} := by
  let γ := j.val.2.2.val
  have hshort (i : Fin 2) : γ i∈shortSimpleFamily H X L :=
    Finset.mem_filter.mpr ⟨(H.mem_shortPrimitive X L _).mpr (j.property i),
      T.orbit_simple j.val.2.1.val X γ j.val.2.2.property i⟩
  let p : Pair H X L := (⟨γ 0,hshort 0⟩,⟨γ 1,hshort 1⟩)
  refine ⟨p,j.val.1,j.val.2.1,?_⟩
  have he : tuple H p=γ := by funext i;fin_cases i <;> rfl
  rw [he]
  exact j.val.2.2.property

lemma shortToPair_tuple (X : G.Moduli g n (fun _ => 0)) (L : ℝ) (j : ShortIndex H T X L) :
    tuple H (shortToPair H T X L j).val=j.val.2.2.val := by funext i;fin_cases i <;> rfl

/-- Actual curves determine BOTH cap sizes via their unique original
planar-side cusp labels; no cap swap or extra factor2 is permitted. -/
lemma cap_type_unique (hg : 1≤g) {X : G.Moduli g n (fun _ => 0)}
    (γ : Fin 2→H.Primitive g n X) (k l : CapType n)
    (o : GeneralPlanarStarOrbit T g n 2 (capCounts k))
    (p : GeneralPlanarStarOrbit T g n 2 (capCounts l))
    (ho : T.orbitMem o.val X γ) (hp : T.orbitMem p.val X γ) : k=l := by
  have hv (i : Fin 2) : capCounts k i=capCounts l i := by
    obtain ⟨S,hS,hSk⟩ := generalPlanarOrbit_curve_planar T hg (capCounts k)
      ⟨o.val,generalPlanarStarOrbit_typed T g n 2 (capCounts k) o⟩ X γ ho i
    obtain ⟨U,hU,hUl⟩ := generalPlanarOrbit_curve_planar T hg (capCounts l)
      ⟨p.val,generalPlanarStarOrbit_typed T g n 2 (capCounts l) p⟩ X γ hp i
    have he : S=U := Option.some.inj (hS.symm.trans hU)
    subst U
    exact hSk.symm.trans hUl
  apply Subtype.ext
  exact Prod.ext (Fin.ext (hv 0)) (Fin.ext (hv 1))

lemma shortToPair_bijective (hg : 1≤g) (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    Function.Bijective (shortToPair H T X L) := by
  constructor
  · rintro ⟨⟨k,o,γ⟩,hj⟩ ⟨⟨l,p,δ⟩,hk⟩ he
    have hγ : γ.val=δ.val := by
      have ht := congrArg (fun q => tuple H q.val) he
      rw [shortToPair_tuple,shortToPair_tuple] at ht
      exact ht
    have hkl : k=l := cap_type_unique H T hg γ.val k l o p γ.property (hγ ▸ δ.property)
    subst l
    have hop : o=p := Subtype.ext (orbitMem_unique T o.val p.val X γ.val γ.property (hγ ▸ δ.property))
    subst p
    have hgd : γ=δ := Subtype.ext hγ
    cases hgd
    rfl
  · intro p
    obtain ⟨k,o,ho⟩ := p.property
    let γ := tuple H p.val
    have hl : ∀i,H.length (γ i)≤L := by
      intro i
      fin_cases i
      · exact curve_length_le H p.val.1
      · exact curve_length_le H p.val.2
    let j : ShortIndex H T X L := ⟨⟨k,o,⟨γ,ho⟩⟩,hl⟩
    refine ⟨j,?_⟩
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> rfl

def shortIndexEquiv (hg : 1≤g) (X : G.Moduli g n (fun _ => 0)) (L : ℝ) :
    ShortIndex H T X L ≃ {p : Pair H X L // Leading H T p} :=
  Equiv.ofBijective (shortToPair H T X L) (shortToPair_bijective H T hg X L)

end WP.V5.Stage1.TwoPlanarCaps
