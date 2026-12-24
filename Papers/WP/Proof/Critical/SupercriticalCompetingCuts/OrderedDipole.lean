import Papers.WP.Proof.Critical.SupercriticalCompetingCuts.DipoleCatalogue

noncomputable section
set_option autoImplicit false
open Set
open scoped Classical BigOperators
namespace WP.V5.CompetingCuts
open WP WP.External WP.Critical
universe u v w z

def reverseTwo : Equiv.Perm (Fin 2) where
  toFun:=Fin.rev
  invFun:=Fin.rev
  left_inv:=Fin.rev_rev
  right_inv:=Fin.rev_rev

def reverseDipoleRealization {n r : ℕ} {D : MulticurveCutData n r}
    (R : (dipoleSkeleton r).Realization D) : (dipoleSkeleton r).Realization D where
  vertices:=R.vertices.trans reverseTwo
  flip:=fun e => !(R.flip e)
  edge_eq:=by
    intro e b
    change (R.vertices (D.edgeVertex (e,b))).rev=if !(R.flip e) then b.rev else b
    rw [R.edge_eq e b]
    cases R.flip e <;> simp [dipoleSkeleton]

lemma reverseDipole_genus {n r : ℕ} {D : MulticurveCutData n r}
    (R : (dipoleSkeleton r).Realization D) (b : Fin 2) :
    (reverseDipoleRealization R).genus b=R.genus b.rev := rfl

/-- Only the naming of the two ACTUAL sides is chosen; no graph, genus,
cusp label, physical length or source statistic is changed. -/
def orderedTwoSideRealization {n r : ℕ} (D : MulticurveCutData n r) (hr : 0 < r)
    (hD : TwoSide D) : (dipoleSkeleton r).Realization D :=
  let R := twoSideRealization D hr hD
  if R.genus 0 ≤ R.genus 1 then R else reverseDipoleRealization R

lemma orderedTwoSide_genus_le {n r : ℕ} (D : MulticurveCutData n r) (hr : 0 < r)
    (hD : TwoSide D) :
    (orderedTwoSideRealization D hr hD).genus 0 ≤ (orderedTwoSideRealization D hr hD).genus 1 := by
  dsimp only [orderedTwoSideRealization]
  split_ifs with h
  · exact h
  · simpa only [reverseDipole_genus,show (0:Fin 2).rev=1 by decide,
      show (1:Fin 2).rev=0 by decide] using (le_of_not_ge h)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

abbrev TwoSideOrbit (g n r : ℕ) := {o : T.Orbit g n r // TwoSide (T.cut o)}

def orderedOrbitRealization {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) :
    (dipoleSkeleton r).Realization (T.cut o.val) := orderedTwoSideRealization (T.cut o.val) hr o.property

lemma orderedOrbit_euler {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) :
    (orderedOrbitRealization T hr o).genus 0+(orderedOrbitRealization T hr o).genus 1+r=g+1 := by
  have he := T.cut_euler o.val
  have hs := (orderedOrbitRealization T hr o).genus_sum
  rw [←hs,Fin.sum_univ_two,o.property.1] at he
  omega

/-- Every original connected two-side cut injects into its actual smaller
GENUS and individually named cusp assignment. The larger genus is recovered
by the original Euler equation, including genus-zero and empty-cusp branches. -/
def twoSideAllocation {g n r : ℕ} (hr : 0 < r) (o : TwoSideOrbit T g n r) :
    Fin (g+1) × (Fin n → Fin 2) :=
  (⟨(orderedOrbitRealization T hr o).genus 0,by have he:=orderedOrbit_euler T hr o;omega⟩,
    (orderedOrbitRealization T hr o).cusps)

lemma twoSideAllocation_injective {g n r : ℕ} (hr : 0 < r) :
    Function.Injective (twoSideAllocation T (g:=g) (n:=n) hr) := by
  intro o p he
  let R := orderedOrbitRealization T hr o
  let S := orderedOrbitRealization T hr p
  have hi : R.genus 0=S.genus 0 := congrArg (fun a : Fin (g+1) × (Fin n → Fin 2) => a.1.val) he
  have heo := orderedOrbit_euler T hr o
  have hep := orderedOrbit_euler T hr p
  have hj : R.genus 1=S.genus 1 := by dsimp [R,S] at *;omega
  have hg : R.genus=S.genus := by funext b;fin_cases b;exact hi;exact hj
  have hc : R.cusps=S.cusps := congrArg Prod.snd he
  have hD : (dipoleSkeleton r).cutData R.genus R.cusps=(dipoleSkeleton r).cutData S.genus S.cusps := by
    rw [hg,hc]
  have I := R.isomorphism
  rw [hD] at I
  exact Subtype.ext (T.cut_classifies o.val p.val ⟨I.trans S.isomorphism.symm⟩)

end WP.V5.CompetingCuts
