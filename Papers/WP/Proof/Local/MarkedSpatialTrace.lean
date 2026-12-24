import Papers.WP.Proof.Local.MarkedSpatialFixed
import Papers.WP.Proof.Local.MarkedSpatialNormal

/-! The marked path estimate uses the same ordered edge indices as
the actual angular displacement test. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set
open scoped ENNReal

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open OrdinarySpatialCylinder

def address (p : List Slot) : List ℕ := p.map fun z => z.rank.val

theorem reaches_iff_address (s : MarkedSpatialShape) (u : List ℕ) :
    u ∈ s.cylinder.rankPaths ↔ ∃ p, Reaches s p ∧ address p = u := by
  induction s generalizing u with
  | node m q ih =>
    rw [cylinder,rankPaths,List.mem_cons]
    constructor
    · rintro (rfl|hu)
      · exact ⟨[],.here _,rfl⟩
      obtain ⟨l,hl,hu⟩ := List.mem_flatten.mp hu
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      obtain ⟨u,hmem,rfl⟩ := List.mem_map.mp hu
      obtain ⟨p,hp,rfl⟩ := (ih i u).mp hmem
      exact ⟨_,.next i hp,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      cases hp with
      | here => exact Or.inl rfl
      | @next _ _ i p hp =>
        right
        exact List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,
          List.mem_map.mpr ⟨_,(ih i _).mpr ⟨p,hp,rfl⟩,rfl⟩⟩

def peel (u a : List ℕ) := a.foldl (fun v i => ordinarySpatialBranchSuffix i v) u

theorem peel_eq {J : Type} (p : J → List ℕ) (a : List ℕ) (j : J) :
    markedPathTail p a j = peel (p j) a := by
  induction a generalizing p with
  | nil => rfl
  | cons i a ih =>
    exact ih (fun j => ordinarySpatialBranchSuffix i (p j))

theorem peel_nil (a : List ℕ) : peel [] a = [] := by
  induction a with
  | nil => rfl
  | cons i a ih => exact ih

abbrev Site := List ℕ × (ℕ × ℕ)

def slotAt (u : List ℕ) (z : Site) : Option Slot :=
  match peel u z.1 with
  | [] => none
  | i :: _ => if h : i < z.2.1 then some ⟨z.2,⟨i,h⟩⟩ else none

theorem slotAt_shift (s : MarkedSpatialShape) (u a : List ℕ) :
    (s.sites a).filterMap (slotAt u) =
      (s.sites []).filterMap (slotAt (peel u a)) := by
  induction s generalizing u a with
  | node m q ih =>
    rw [sites,sites,List.filterMap_cons,List.filterMap_cons]
    have hr : slotAt u (a,m) = slotAt (peel u a) ([],m) := by rfl
    rw [hr]
    have hh (i : Fin m.1) :
        ((q i).sites (a ++ [i.val])).filterMap (slotAt u) =
          ((q i).sites ([] ++ [i.val])).filterMap (slotAt (peel u a)) := by
      rw [ih i u,ih i (peel u a)]
      simp only [peel,List.foldl_append,List.foldl_nil]
    simp only [List.filterMap_flatten,List.map_ofFn,Function.comp_def,hh]

theorem slotAt_empty (zs : List Site) : zs.filterMap (slotAt []) = [] := by
  induction zs with
  | nil => rfl
  | cons z zs _ => simp [slotAt,peel_nil]

private theorem flatten_single {α : Type} {k : ℕ} (f : Fin k → List α)
    (i : Fin k) (hf : ∀ j, i ≠ j → f j = []) :
    (List.ofFn f).flatten = f i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    rw [List.ofFn_succ, List.flatten_cons]
    cases i using Fin.cases with
    | zero =>
      have hz : (fun i : Fin k => f i.succ) = fun _ => [] :=
        funext fun i => hf _ (Fin.succ_ne_zero i).symm
      rw [hz]
      simp
    | succ i =>
      rw [hf 0 (Fin.succ_ne_zero i), List.nil_append]
      exact ih _ i (fun j h => hf _ (fun he => h (Fin.succ_injective _ he)))

theorem Reaches.trace_eq {s : MarkedSpatialShape} {p : List Slot} (hp : Reaches s p) :
    (s.sites []).filterMap (slotAt (address p)) = p := by
  induction hp with
  | here => exact slotAt_empty _
  | @next m q i p hp ih =>
    have hhead : slotAt (address (⟨m,i⟩ :: p)) ([],m) = some ⟨m,i⟩ := by
      simp [slotAt,address,peel,i.isLt]
    rw [sites,List.filterMap_cons,hhead]
    simp only [List.filterMap_flatten,List.map_ofFn,Function.comp_def,List.nil_append]
    rw [flatten_single _ i]
    · rw [slotAt_shift]
      have h : peel (address (⟨m,i⟩ :: p)) [i.val] = address p := by
        simp [peel,address,ordinarySpatialBranchSuffix]
      rw [h,ih]
    · intro j hj
      rw [slotAt_shift]
      have h : peel (address (⟨m,i⟩ :: p)) [j.val] = [] := by
        simp [peel,address,ordinarySpatialBranchSuffix,show i.val ≠ j.val from
          fun he => hj (Fin.ext he)]
      rw [h,slotAt_empty]

def siteMoment (r : ℕ) (u : List ℕ) (z : Site) : ℝ :=
  ((slotAt u z).map (slotMoment r)).getD 0

theorem sum_siteMoment (r : ℕ) (u : List ℕ) (zs : List Site) :
    (zs.map (siteMoment r u)).sum =
      ((zs.filterMap (slotAt u)).map (slotMoment r)).sum := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons,List.sum_cons,List.filterMap_cons,siteMoment,ih]
    cases slotAt u z <;> simp

def pathMoment (s : MarkedSpatialShape) (r : ℕ) (u : List ℕ) : ℝ :=
  ((s.sites []).map (siteMoment r u)).sum

theorem Reaches.pathMoment_eq {s : MarkedSpatialShape} {p : List Slot}
    (hp : Reaches s p) (r : ℕ) :
    s.pathMoment r (address p) = (p.map (slotMoment r)).sum := by
  rw [pathMoment,sum_siteMoment,hp.trace_eq]

theorem pathMoment_bound {s : MarkedSpatialShape} {r D : ℕ} {a : ℝ}
    (hs : s.code ∉ badPrefix r D a)
    (u : List ℕ) (hu : u ∈ s.cylinder.rankPaths) (hd : u.length ≤ D) :
    |s.pathMoment r u - u.length * (oneStep (slotPower (r+1))).toReal| < a := by
  obtain ⟨p,hp,rfl⟩ := (reaches_iff_address s u).mp hu
  have hl : (address p).length = p.length := by simp [address]
  rw [hl] at hd
  rw [hp.pathMoment_eq,hl]
  exact lt_of_not_ge fun h => hs (mem_iUnion₂.mpr
    ⟨p.length,Finset.mem_range.mpr (by omega),s,rfl,p,hp,rfl,h⟩)

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
