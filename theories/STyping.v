From Stdlib Require Import Utf8 List.
From Sulfur Require Import All.
Import ListNotations.

(* Source theory *)

Inductive ssort :=
| sType | sPType | sSProp.

Fixpoint smax S i j :=
  match S with
  | sSProp => 0
  | _ => max i j
  end.

#[variable=svar]
Sulfur Syntax sterm :=
  | sSort : ssort → nat → sterm
  | sPi : ssort → ssort → sterm → (sterm → sterm) → sterm
  | sLam : ssort → ssort → sterm → (sterm → sterm) → sterm
  | sApp : ssort → ssort → sterm → sterm → sterm
                                           
  | sbot : sterm
  | sbotelim : ssort → sterm → sterm
                                           
  | sEq : ssort → sterm → sterm → sterm
  | srefl : ssort → sterm → sterm
  | stransport :
      ssort → ssort → (sterm → sterm) → sterm → sterm → sterm → sterm → sterm
    (* stransport S S' P u v e pu *)

  | sAcc : ssort → (sterm → sterm → sterm) → sterm → sterm
  | sAcc_intro :
      ssort → (sterm → sterm → sterm) → sterm → (sterm → sterm → sterm) → sterm
  | sAcc_rect :
      ssort → ssort →
      (sterm → sterm → sterm) → (sterm → sterm) → 
      (sterm → sterm → sterm) → sterm → sterm → sterm
    (* sAcc_rect S S' R P ih x h *)
.

Notation sType_ i := (sSort sType i).
Notation sPType_ i := (sSort sPType i).
Notation sSProp_ := (sSort sSProp 0).

Notation sT := sType.
Notation sP := sPType.
Notation sS := sSProp.

Sulfur Judgment styping : sterm → sterm → Prop
  with context Γ of (sterm * ssort)
    with variable(type_svar) x A _ => styping x A :=
                                     
| stype_T (i : nat) :
    ─────────────────────────────────────
    styping (sSort sType i) (sSort sType (S i))

| stype_P (i : nat) :
    ─────────────────────────────────────
    styping (sSort sPType i) (sSort sType (S i))

| stype_S :
    ─────────────────────────────────────
    styping (sSort sSProp 0) (sSort sType 0)
  
| stype_Pi (S S' : ssort) (i j : nat) A (B : sterm → sterm) :
    styping A (sSort S i) ;
    x ↦ (A, S) ⊢ styping (B x) (sSort S' j)
    ─────────────────────────────────────
    styping (sPi S S' A B) (sSort S' (smax S' i j))

| stype_Lam (S S' : ssort) (i j : nat) A (B t : sterm → sterm) :
    styping A (sSort S i) ;
    x ↦ (A, S) ⊢ styping (B x) (sSort S' j) ;
    x ↦ (A, S) ⊢ styping (t x) (B x)
    ─────────────────────────────────────
    styping (sLam S S' A t) (sPi S S' A B)

| stype_App (S S' : ssort) A (B : sterm → sterm) u v :
    styping u (sPi S S' A B) ;
    styping v A
    ─────────────────────────────────────
    styping (sApp S S' u v) (B v)

| stype_Eq (S : ssort) (i : nat) A u v :
    styping A (sSort S i) ;
    styping u A ;
    styping v A
    ─────────────────────────────────────
    styping (sEq S u v) (sSort sSProp 0)

| stype_refl (S : ssort) (i : nat) A u :
    styping A (sSort S i) ;
    styping u A
    ─────────────────────────────────────
    styping (srefl S u) (sEq S u u)

| stype_transport (S S' : ssort) (i j : nat) A (P : sterm → sterm) u v e pu :
    styping A (sSort S i) ;
    x ↦ (A, S) ⊢ styping (P x) (sSort S' j) ;
    styping u A ;
    styping v A ;
    styping e (sEq S u v) ;
    styping pu (P u)
    ─────────────────────────────────────
    styping (stransport S S' P u v e pu) (P v)

| stype_bot :
    ─────────────────────────────────────
    styping sbot (sSort sSProp 0)

| stype_botelim (S : ssort) (i : nat) A b :
    styping A (sSort S i) ;
    styping b sbot
    ─────────────────────────────────────
    styping (sbotelim S b) A

| stype_Acc (S : ssort) (i j : nat) A (R : sterm → sterm → sterm) x :
    styping A (sSort S i) ;
    a ↦ (A, S), b ↦ (A, S) ⊢ styping (R a b) (sSort sPType j) ;
    styping x A
    ─────────────────────────────────────
    styping (sAcc S R x) (sSort sSProp 0)

| stype_Acc_intro (S : ssort) (i j : nat) A
  (R : sterm → sterm → sterm) x (h : sterm → sterm → sterm) :
    styping A (sSort S i) ;
    a ↦ (A, S), b ↦ (A, S) ⊢ styping (R a b) (sSort sPType j) ;
    styping x A ;
    y ↦ (A, S), hr ↦ (R y x, sPType) ⊢ styping (h y hr) (sAcc S R y)
    ─────────────────────────────────────
    styping (sAcc_intro S R x h) (sAcc S R x)

| stype_Acc_rect (S S' : ssort) (i j k : nat) A (R : sterm → sterm → sterm)
  (P : sterm → sterm) x (ih : sterm → sterm → sterm) h :
    styping A (sSort S i) ;
    a ↦ (A, S), b ↦ (A, S) ⊢ styping (R a b) (sSort sPType j) ;
    x ↦ (A, S) ⊢ styping (P x) (sSort S' j) ;
    styping x A ;
    x ↦ (A, S), hp ↦ (sPi S S' A (fun y => sPi sPType S' (R y x) (fun _ => P y)), S') ⊢
      styping (ih x hp) (P x) ;
    styping h (sAcc S R x)
    ─────────────────────────────────────
    styping (sAcc_rect S S' R P ih x h) (sAcc S R x)
    
| stype_conv (S : ssort) (i : nat) A A' t :
    styping t A ;
    sconv A A' (sSort S i)
    ─────────────────────────────────────
    styping t A'

with sconv : sterm → sterm → sterm → Prop
  with context Γ :=
         
| sbeta (S S' : ssort) A (B b : sterm → sterm) u :
    x ↦ (A, S) ⊢ styping (b x) (B x) ;
    styping u A
    ────────────────────────────────────
    sconv (sApp S S' (sLam S S' A b) u) (b u) (B u)

| scong_Pi (S S' : ssort) (i j : nat) A A' (B B' : sterm → sterm) :
    sconv A A' (sSort S i) ;
    x ↦ (A, S) ⊢ sconv (B x) (B' x) (sSort S' j)
    ──────────────────────────────────────────
    sconv (sPi S S' A B) (sPi S S' A' B') (sSort S' (smax S' i j))

| scong_lam (S S' : ssort) (i : nat) A A' (B b b' : sterm → sterm) :
    sconv A A' (sSort S i) ;
    x ↦ (A, S) ⊢ sconv (b x) (b' x) (B x)
    ─────────────────────────────────────
    sconv (sLam S S' A b) (sLam S S' A' b') (sPi S S' A B)

| scong_app (S S' : ssort) A (B : sterm → sterm) u u' v v' :
    sconv u u' (sPi S S' A B) ;
    sconv v v' A
    ─────────────────────────────────────
    sconv (sApp S S' u v) (sApp S S' u' v') (B u)

| sconv_refl u A :
    styping u A
    ─────────────────────────────────────
    sconv u u A

| sconv_sym u v A :
    sconv u v A
    ─────────────────────────────────────
    sconv v u A

| sconv_trans u v w A :
    sconv u v A ;
    sconv v w A
    ─────────────────────────────────────
    sconv u w A

| proof_irr u v A :
    styping A (sSort sSProp 0) ;
    styping u A ;
    styping v A
    ─────────────────────────────────────
    sconv u v A
.
