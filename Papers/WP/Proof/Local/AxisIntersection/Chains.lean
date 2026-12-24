import Papers.WP.Proof.Local.AxisIntersection.Intersection
import Mathlib.Logic.Relation

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.AxisIntersection
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.BasedCarrier

/-- A finite path of exactly n edges in the original relation. This is only
a witness presentation of ReflTransGen, not a substitute counting measure. -/
def exactPath {I : Type*} (r : I → I → Prop) : ℕ → I → I → Prop :=
  Nat.rec (fun a b => a=b) (fun _ previous a b => ∃ c, previous a c ∧ r c b)

theorem reflTransGen_iff_exists_exactPath {I : Type*} (r : I → I → Prop) (a b : I) :
    Relation.ReflTransGen r a b ↔ ∃ n, exactPath r n a b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail b c _h hbc ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n+1,b,hn,hbc⟩
  · rintro ⟨n,hn⟩
    induction n generalizing b with
    | zero => cases hn; exact .refl
    | succ n ih =>
      obtain ⟨c,hc,hcb⟩ := hn
      exact (ih c hc).tail hcb

theorem measurableSet_exactPath {S I : Type*} [MeasurableSpace S] [Countable I]
    (r : S → I → I → Prop) (hr : ∀ i j, MeasurableSet {s | r s i j})
    (n : ℕ) (a b : I) : MeasurableSet {s | exactPath (r s) n a b} := by
  induction n generalizing b with
  | zero =>
    by_cases h : a=b <;> simp [exactPath,h]
  | succ n ih =>
    have he : {s | exactPath (r s) (n+1) a b} =
        ⋃ c : I, {s | exactPath (r s) n a c ∧ r s c b} := by
      ext s
      simp only [exactPath,mem_ofPred_eq,mem_iUnion]
    rw [he]
    exact MeasurableSet.iUnion fun c => (ih c).inter (hr c b)

/-- Countable finite reachability is Borel whenever the actual edge tests
are Borel. No selector or arbitrary analytic projection is used. -/
theorem measurableSet_reflTransGen {S I : Type*} [MeasurableSpace S] [Countable I]
    (r : S → I → I → Prop) (hr : ∀ i j, MeasurableSet {s | r s i j}) (a b : I) :
    MeasurableSet {s | Relation.ReflTransGen (r s) a b} := by
  have he : {s | Relation.ReflTransGen (r s) a b} =
      ⋃ n : ℕ, {s | exactPath (r s) n a b} := by
    ext s
    simp only [mem_ofPred_eq,mem_iUnion,reflTransGen_iff_exists_exactPath]
  rw [he]
  exact MeasurableSet.iUnion fun n => measurableSet_exactPath r hr n a b

/-- Actual PSL word evaluations on a fixed countable reference index give
Borel finite axis-intersection chains. Elliptic/parabolic/identity values
remain literal minimum loci; the geometric consumer supplies its own axial
and graph hypotheses rather than changing this Borel definition. -/
theorem measurableSet_axisChain {S I : Type*} [MeasurableSpace S] [Countable I]
    (a : I → S → PSL2) (ha : ∀ i, Measurable (a i)) (i j : I) :
    MeasurableSet {s | Relation.ReflTransGen
      (fun u v : I => (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i j} :=
  measurableSet_reflTransGen _
    (fun u v => measurableSet_axisIntersection_of_measurable (a u) (a v) (ha u) (ha v)) i j

/-- The universal countable deck/reference-word family of finite-chain
conditions is still Borel. This is only the edge/path part of the actual
full-support dictionary, with no full-support event assumed as a field. -/
theorem measurableSet_all_axisChains {S I J : Type*} [MeasurableSpace S]
    [Countable I] [Countable J] (a : I → S → PSL2) (ha : ∀ i, Measurable (a i))
    (i : I) (target : J → I) :
    MeasurableSet {s | ∀ g : J, Relation.ReflTransGen
      (fun u v : I => (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} := by
  have he : {s | ∀ g : J, Relation.ReflTransGen
      (fun u v : I => (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} =
      ⋂ g : J, {s | Relation.ReflTransGen
        (fun u v : I => (axisSet (a u s) ∩ axisSet (a v s)).Nonempty) i (target g)} := by
    ext s
    simp only [mem_ofPred_eq,mem_iInter]
  rw [he]
  exact MeasurableSet.iInter fun g => measurableSet_axisChain a ha i (target g)

end WP.V5.Local.AxisIntersection
