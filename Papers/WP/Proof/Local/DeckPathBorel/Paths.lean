import Papers.WP.Proof.Local.DeckPathBorel.Exists
import Mathlib.Logic.Relation

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.DeckPathBorel
open WP.V5.Local WP.V5.Local.Representation

/-- Exact finite paths whose intermediate translating elements belong to the
actual varying subgroup. This is only an existence certificate, not a path
count or a substitute for an ordered-factorial statistic. -/
def deckPath {S I : Type*} (Gamma : S → SurfaceGroup)
    (r : S → (I × PSL2) → (I × PSL2) → Prop) : ℕ → S → (I × PSL2) → (I × PSL2) → Prop :=
  Nat.rec (fun _ u v => u=v) (fun _ previous s u v =>
    ∃ (i : I) (g : PSL2), g ∈ (Gamma s).val.group ∧ previous s u (i,g) ∧ r s (i,g) v)

theorem measurableSet_deckPath {S I : Type*} [MeasurableSpace S]
    [MeasurableSpace I] [MeasurableEq I] [Countable I]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (r : S → (I × PSL2) → (I × PSL2) → Prop)
    (hr : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | r p.1.1 p.1.2 p.2}) (n : ℕ) :
    MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) |
      deckPath Gamma r n p.1.1 p.1.2 p.2} := by
  induction n with
  | zero =>
    have hi : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | p.1.2.1=p.2.1} :=
      measurableSet_eq_fun (measurable_fst.comp (measurable_snd.comp measurable_fst))
        (measurable_fst.comp measurable_snd)
    have hg : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | p.1.2.2=p.2.2} :=
      measurableSet_eq_fun (measurable_snd.comp (measurable_snd.comp measurable_fst))
        (measurable_snd.comp measurable_snd)
    convert hi.inter hg using 1
    ext p
    exact ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
      fun h => Prod.ext h.1 h.2⟩
  | succ n ih =>
    have he : {p : (S × (I × PSL2)) × (I × PSL2) |
        deckPath Gamma r (n+1) p.1.1 p.1.2 p.2} =
        ⋃ i : I, {p : (S × (I × PSL2)) × (I × PSL2) |
          ∃ g : PSL2, g ∈ (Gamma p.1.1).val.group ∧
            (deckPath Gamma r n p.1.1 p.1.2 (i,g) ∧ r p.1.1 (i,g) p.2)} := by
      ext p
      simp only [deckPath,mem_ofPred_eq,mem_iUnion]
    rw [he]
    apply MeasurableSet.iUnion
    intro i
    have hprevious : MeasurableSet {p : ((S × (I × PSL2)) × (I × PSL2)) × PSL2 |
        deckPath Gamma r n p.1.1.1 p.1.1.2 (i,p.2)} := by
      exact ih.preimage (show Measurable
        (fun p : ((S × (I × PSL2)) × (I × PSL2)) × PSL2 =>
          ((p.1.1.1,p.1.1.2),(i,p.2))) from by fun_prop)
    have hedge : MeasurableSet {p : ((S × (I × PSL2)) × (I × PSL2)) × PSL2 |
        r p.1.1.1 (i,p.2) p.1.2} := by
      exact hr.preimage (show Measurable
        (fun p : ((S × (I × PSL2)) × (I × PSL2)) × PSL2 =>
          ((p.1.1.1,(i,p.2)),p.1.2)) from by fun_prop)
    exact measurableSet_exists_deck (fun p : (S × (I × PSL2)) × (I × PSL2) => Gamma p.1.1)
      (hGamma.comp (measurable_fst.comp measurable_fst)) _ (hprevious.inter hedge)

/-- The ordinary guard that the endpoints of an edge are actual vertices. -/
def deckEdge {S I : Type*} (Gamma : S → SurfaceGroup)
    (r : S → (I × PSL2) → (I × PSL2) → Prop) (s : S) (u v : I × PSL2) : Prop :=
  u.2 ∈ (Gamma s).val.group ∧ v.2 ∈ (Gamma s).val.group ∧ r s u v

theorem reflTransGen_iff_exists_deckPath {S I : Type*} (Gamma : S → SurfaceGroup)
    (r : S → (I × PSL2) → (I × PSL2) → Prop)
    (hvertices : ∀ s u v, r s u v → u.2 ∈ (Gamma s).val.group ∧ v.2 ∈ (Gamma s).val.group)
    (s : S) (u v : I × PSL2) :
    Relation.ReflTransGen (r s) u v ↔ ∃ n, deckPath Gamma r n s u v := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail b c _h hbc ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,b.1,b.2,(hvertices s b c hbc).1,hn,hbc⟩
  · rintro ⟨n,hn⟩
    induction n generalizing v with
    | zero => cases hn;exact .refl
    | succ n ih =>
      obtain ⟨i,g,_hg,hpath,hedge⟩ := hn
      exact (ih (i,g) hpath).tail hedge

theorem measurableSet_deckEdge {S I : Type*} [MeasurableSpace S] [MeasurableSpace I]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (r : S → (I × PSL2) → (I × PSL2) → Prop)
    (hr : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | r p.1.1 p.1.2 p.2}) :
    MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | deckEdge Gamma r p.1.1 p.1.2 p.2} := by
  have hu : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) |
      p.1.2.2 ∈ (Gamma p.1.1).val.group} :=
    measurableSet_deckMembership.preimage
      ((hGamma.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_fst)))
  have hv : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) |
      p.2.2 ∈ (Gamma p.1.1).val.group} :=
    measurableSet_deckMembership.preimage
      ((hGamma.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_snd))
  exact hu.inter (hv.inter hr)

/-- Actual varying-deck finite reachability is Borel. Every group quantifier
uses the proved literal counting kernel; there is no Borel enumeration,
reference marking or family measurability assumption added. -/
theorem measurableSet_reflTransGen_deck {S I : Type*} [MeasurableSpace S]
    [MeasurableSpace I] [MeasurableEq I] [Countable I]
    (Gamma : S → SurfaceGroup) (hGamma : Measurable Gamma)
    (r : S → (I × PSL2) → (I × PSL2) → Prop)
    (hr : MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) | r p.1.1 p.1.2 p.2}) :
    MeasurableSet {p : (S × (I × PSL2)) × (I × PSL2) |
      Relation.ReflTransGen (deckEdge Gamma r p.1.1) p.1.2 p.2} := by
  have he : {p : (S × (I × PSL2)) × (I × PSL2) |
      Relation.ReflTransGen (deckEdge Gamma r p.1.1) p.1.2 p.2} =
      ⋃ n : ℕ, {p : (S × (I × PSL2)) × (I × PSL2) |
        deckPath Gamma (deckEdge Gamma r) n p.1.1 p.1.2 p.2} := by
    ext p
    simp only [mem_ofPred_eq,mem_iUnion,reflTransGen_iff_exists_deckPath Gamma
      (deckEdge Gamma r) (fun _ _ _ h => ⟨h.1,h.2.1⟩)]
  rw [he]
  exact MeasurableSet.iUnion fun n =>
    measurableSet_deckPath Gamma hGamma (deckEdge Gamma r) (measurableSet_deckEdge Gamma hGamma r hr) n

end WP.V5.Local.DeckPathBorel
