import Papers.WP.Proof.Combinatorics.RootedClasses.Rigidity
import Papers.WP.Proof.Combinatorics.AnchoredLeading.Classes
import Papers.WP.Proof.Combinatorics.RootedGenus.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 0
noncomputable section
open scoped BigOperators Classical
universe u v w z
namespace WP.V5.Stage1.RootedClasses
open WP.External WP.Critical WP.V5.Stage1.RootedGenus

/-- Actual original multicurve classes admitting the selected original
component genera. The exterior genera and EVERY original cusp label remain
free. This is original cut data, not an expected class-count field. -/
def RootedOrbits {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) :=
  {o : T.Orbit g n r // ∃ R : S.Realization (T.cut o), ∀ i∈U, R.genus i=h i}

instance {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ) :
    Fintype (RootedOrbits T S U h (g:=g) (n:=n)) :=
  inferInstanceAs (Fintype {o : T.Orbit g n r // ∃ R : S.Realization (T.cut o), ∀ i∈U, R.genus i=h i})

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r q : ℕ} (S : CutSkeleton r q) (U : Finset (Fin q)) (h : Fin q → ℕ)

def selectedRealization (o : RootedOrbits T S U h (g:=g) (n:=n)) : S.Realization (T.cut o.val) :=
  Classical.choose o.property

lemma selectedRealization_roots (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    ∀ i∈U, (selectedRealization T S U h o).genus i=h i := Classical.choose_spec o.property

def selectedGenus (o : RootedOrbits T S U h (g:=g) (n:=n)) : Fin q → ℕ :=
  (selectedRealization T S U h o).genus

def selectedCusps (o : RootedOrbits T S U h (g:=g) (n:=n)) : Fin n → Fin q :=
  (selectedRealization T S U h o).cusps

def selectedIsomorphism (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    (T.cut o.val).Isomorphism (S.cutData (selectedGenus T S U h o) (selectedCusps T S U h o)) :=
  (selectedRealization T S U h o).isomorphism

lemma realization_euler (o : T.Orbit g n r) (R : S.Realization (T.cut o)) :
    (∑ i, R.genus i)+r+1=g+q := by
  have hc := T.cut_euler o
  have hs := R.genus_sum
  have hQ := Fintype.card_congr R.vertices
  simp only [Fintype.card_fin] at hQ
  rw [hs]
  omega

lemma selectedGenus_complete (hS : S.Connected) (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    selectedGenus T S U h o ∈ completeGenusFamily r U h g := by
  apply (completeGenusFamily_exact S hS U h g _).mpr
  exact ⟨selectedRealization_roots T S U h o,realization_euler T S o.val (selectedRealization T S U h o)⟩

lemma selectedAllocation_stable (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    ∀ i, Stable ((S.cutData (selectedGenus T S U h o) (selectedCusps T S U h o)).genus i)
      ((S.cutData (selectedGenus T S U h o) (selectedCusps T S U h o)).boundaryCount i) :=
  (selectedRealization T S U h o).stable (T.cut_stable o.val)

/-- ALL stable original Euler/genus/cusp assignments. The impossible genus
prefix is retained exactly by completeGenusFamily, not truncated away. -/
def completeAssignments : Finset ((Fin q → ℕ)×(Fin n → Fin q)) :=
  ((completeGenusFamily r U h g).product Finset.univ).filter
    (fun z => ∀ i, Stable ((S.cutData z.1 z.2).genus i) ((S.cutData z.1 z.2).boundaryCount i))

def selectedAssignment (hS : S.Connected) (o : RootedOrbits T S U h (g:=g) (n:=n)) :
    completeAssignments S U h (g:=g) (n:=n) :=
  ⟨(selectedGenus T S U h o,selectedCusps T S U h o),
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨selectedGenus_complete T S U h hS o,Finset.mem_univ _⟩,
      selectedAllocation_stable T S U h o⟩⟩

/-- Original cut classification makes the TRUE chosen full assignment
injective; no asymptotic, cardinality or class formula is a premise. -/
theorem selectedAssignment_injective (hS : S.Connected) :
    Function.Injective (selectedAssignment T S U h hS (g:=g) (n:=n)) := by
  intro o p he
  have hp := congrArg Subtype.val he
  have ha := congrArg Prod.fst hp
  have hc := congrArg Prod.snd hp
  have io := selectedIsomorphism T S U h o
  have ip := selectedIsomorphism T S U h p
  change selectedGenus T S U h o=selectedGenus T S U h p at ha
  change selectedCusps T S U h o=selectedCusps T S U h p at hc
  rw [ha,hc] at io
  apply Subtype.ext
  exact T.cut_classifies o.val p.val ⟨io.trans ip.symm⟩

end WP.V5.Stage1.RootedClasses
