import Papers.WP.Proof.RandomGeometry.PlanarCutTreeGenus
import Papers.WP.Proof.RandomGeometry.GeneralPlanarTuplePartition
import Papers.WP.Proof.RandomGeometry.CutVolumeTransport

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.DenseAllrCutCode
open WP.External WP.RandomGeometry WP.RandomGeometry.PlanarCut Finset
open scoped ENNReal

/-- Finite ordered physical-edge incidence, with the genus root at vertex zero. -/
def RootedCutShape (r : ℕ) := Fin r×Fin 2→ Fin (r+1)

/-- An exact finite cut code retains BOTH ordered edge endpoints and every
original cusp label. It is data, with no bound or law as a field. -/
def RootedCutCode (n r : ℕ) := RootedCutShape r×(Fin n→ Fin (r+1))

instance rootedCutShapeFintype (r : ℕ) : Fintype (RootedCutShape r) := by
  unfold RootedCutShape;infer_instance

instance rootedCutCodeFintype (n r : ℕ) : Fintype (RootedCutCode n r) := by
  unfold RootedCutCode;infer_instance

/-- Literal reconstruction of the complete labelled cut data from the code. -/
def codedCut (g n r : ℕ) (q : RootedCutCode n r) : MulticurveCutData n r where
  components := r+1
  genus c := if c=0 then g else 0
  cuspVertex := q.2
  edgeVertex := q.1

universe u v w z
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
    {g n r : ℕ} {k : Fin r→ ℕ}

/-- Every original planar edge has its ACTUAL separating genus-zero side. -/
theorem actual_planar_sides (o : GeneralPlanarOrbit T g n r k) :
    ∀e : Fin r,∃U,(T.cut o.val).IsSide e U ∧ (T.cut o.val).SideGenus U 0 := by
  intro e
  obtain ⟨S,hS,_⟩ := o.property e
  obtain ⟨U,hU,hgU,_⟩ := hS
  exact ⟨U,hU,hgU⟩

def actualGenusRoot (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) : Fin (T.cut o.val).components :=
  (exists_unique_genus_root (T.cut o.val) hg (T.cut_connected o.val)
    (T.cut_euler o.val) (actual_planar_sides T o)).choose

theorem actualGenusRoot_spec (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) :
    (T.cut o.val).genus (actualGenusRoot T hg o)=g ∧
      ∀c,c≠actualGenusRoot T hg o → (T.cut o.val).genus c=0 :=
  (exists_unique_genus_root (T.cut o.val) hg (T.cut_connected o.val)
    (T.cut_euler o.val) (actual_planar_sides T o)).choose_spec

/-- Canonical relabelling of the SAME actual connected complementary pieces. -/
def actualRootEquiv (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) :
    Fin (r+1)≃Fin (T.cut o.val).components :=
  vertexEquivRoot (T.cut o.val) (T.cut_connected o.val)
    (fun e=>⟨(actual_planar_sides T o e).choose,(actual_planar_sides T o e).choose_spec.1⟩)
    (actualGenusRoot T hg o)

theorem actualRootEquiv_zero (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) :
    actualRootEquiv T hg o 0=actualGenusRoot T hg o :=
  vertexEquivRoot_zero (T.cut o.val) (T.cut_connected o.val)
    (fun e=>⟨(actual_planar_sides T o e).choose,(actual_planar_sides T o e).choose_spec.1⟩)
    (actualGenusRoot T hg o)

def actualRootedCode (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) : RootedCutCode n r :=
  (fun p=>(actualRootEquiv T hg o).symm ((T.cut o.val).edgeVertex p),
   fun j=>(actualRootEquiv T hg o).symm ((T.cut o.val).cuspVertex j))

/-- Complete cut isomorphism, retaining every original ordered physical edge
and cusp. No graph shape or interior-disjointness result is assumed. -/
def actualRootedCodeIso (hg : 1≤ g) (o : GeneralPlanarOrbit T g n r k) :
    MulticurveCutData.Isomorphism (codedCut g n r (actualRootedCode T hg o)) (T.cut o.val) := by
  classical
  let v := actualRootEquiv T hg o
  have hv := actualRootEquiv_zero T hg o
  have hs := actualGenusRoot_spec T hg o
  refine ⟨v,fun _=>false,?_,?_,?_⟩
  · intro c
    change (T.cut o.val).genus (v c)=(if c=(0 : Fin (r+1)) then g else 0)
    by_cases hc : c=(0 : Fin (r+1))
    · subst c
      simpa only [v,ite_true,hv] using hs.1
    · rw [if_neg hc]
      apply hs.2
      intro he
      apply hc
      apply v.injective
      exact he.trans hv.symm
  · intro j
    exact v.apply_symm_apply _
  · intro e j
    exact v.apply_symm_apply _

/-- All original planar orbits, including every nonstar, inject into the same
finite code data by ORIGINAL cut classification. -/
theorem actualRootedCode_injective (hg : 1≤ g) :
    Function.Injective (actualRootedCode T (n:=n) (r:=r) (k:=k) hg) := by
  intro o p h
  have io := actualRootedCodeIso T hg o
  have ip := actualRootedCodeIso T hg p
  rw [h] at io
  exact Subtype.ext (T.cut_classifies o.val p.val ⟨io.symm.trans ip⟩)

theorem rootedCutShape_card (r : ℕ) : Fintype.card (RootedCutShape r)=(r+1)^(2*r) := by
  simp only [RootedCutShape,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  congr 1
  omega

theorem rootedCutCode_card (n r : ℕ) : Fintype.card (RootedCutCode n r)=(r+1)^(2*r+n) := by
  simp only [RootedCutCode,Fintype.card_prod,rootedCutShape_card,Fintype.card_fun,Fintype.card_fin,pow_add]

/-- A coarse finite catalogue bound only; no asymptotic estimate is inferred
from the exponential cusp-assignment bound. -/
theorem actual_planar_orbit_card_le (hg : 1≤ g) :
    Fintype.card (GeneralPlanarOrbit T g n r k)≤(r+1)^(2*r+n) := by
  rw [←rootedCutCode_card n r]
  exact Fintype.card_le_of_injective _ (actualRootedCode_injective T hg)

#print axioms RootedCutShape
#print axioms RootedCutCode
#print axioms rootedCutShapeFintype
#print axioms rootedCutCodeFintype
#print axioms codedCut
#print axioms actual_planar_sides
#print axioms actualGenusRoot
#print axioms actualGenusRoot_spec
#print axioms actualRootEquiv
#print axioms actualRootEquiv_zero
#print axioms actualRootedCode
#print axioms actualRootedCodeIso
#print axioms actualRootedCode_injective
#print axioms rootedCutShape_card
#print axioms rootedCutCode_card
#print axioms actual_planar_orbit_card_le
end WP.V5.DenseAllrCutCode
