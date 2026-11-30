import Std.Tactic.BVDecide.LRAT.Checker
open Std.Sat Std.Tactic.BVDecide.LRAT
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option cbv.maxSteps 4000000
set_option cbv.warning false
namespace CubeCertificate
def block0 : Array (CNF.Clause Nat) :=
#[[(0,true)],[(1,true)],[(3,true)],[(7,true)],[(0,true),(3,true),(32,false)],[(3,false),(32,true)],[(0,true),(33,false)],[(0,false),(32,true)],[(3,true),(33,false)],[(0,false),(3,false),(33,true)],[(5,true),(6,true),(34,false)],[(6,false),(34,true)],[(5,true),(35,false)],[(5,false),(34,true)],[(6,true),(35,false)],[(5,false),(6,false),(35,true)],[(32,true),(34,true),(36,false)],[(34,false),(36,true)],[(32,true),(35,true),(37,false)],[(35,false),(37,true)],[(32,true),(38,false)],[(32,false),(36,true)],[(33,true),(34,true),(37,false)],[(32,false),(34,false),(37,true)],[(33,true),(35,true),(38,false)],[(32,false),(35,false),(38,true)],[(33,true),(39,false)],[(33,false),(37,true)],[(34,true),(38,false)],[(33,false),(34,false),(38,true)],[(35,true),(39,false)],[(33,false),(35,false),(39,true)],[(9,true),(10,true),(40,false)],[(10,false),(40,true)],[(9,true),(41,false)],[(9,false),(40,true)],[(10,true),(41,false)],[(9,false),(10,false),(41,true)],[(12,true),(15,true),(42,false)],[(15,false),(42,true)]]
def block1 : Array (CNF.Clause Nat) :=
#[[(12,true),(43,false)],[(12,false),(42,true)],[(15,true),(43,false)],[(12,false),(15,false),(43,true)],[(40,true),(42,true),(44,false)],[(42,false),(44,true)],[(40,true),(43,true),(45,false)],[(43,false),(45,true)],[(40,true),(46,false)],[(40,false),(44,true)],[(41,true),(42,true),(45,false)],[(40,false),(42,false),(45,true)],[(41,true),(43,true),(46,false)],[(40,false),(43,false),(46,true)],[(41,true),(47,false)],[(41,false),(45,true)],[(42,true),(46,false)],[(41,false),(42,false),(46,true)],[(43,true),(47,false)],[(41,false),(43,false),(47,true)],[(36,true),(44,true),(48,false)],[(44,false),(48,true)],[(36,true),(45,true),(49,false)],[(45,false),(49,true)],[(36,true),(46,true),(50,false)],[(46,false),(50,true)],[(36,true),(47,true),(51,false)],[(47,false),(51,true)],[(36,true),(52,false)],[(36,false),(48,true)],[(37,true),(44,true),(49,false)],[(36,false),(44,false),(49,true)],[(37,true),(45,true),(50,false)],[(36,false),(45,false),(50,true)],[(37,true),(46,true),(51,false)],[(36,false),(46,false),(51,true)],[(37,true),(47,true),(52,false)],[(36,false),(47,false),(52,true)],[(37,true),(53,false)],[(37,false),(49,true)]]
def block2 : Array (CNF.Clause Nat) :=
#[[(38,true),(44,true),(50,false)],[(37,false),(44,false),(50,true)],[(38,true),(45,true),(51,false)],[(37,false),(45,false),(51,true)],[(38,true),(46,true),(52,false)],[(37,false),(46,false),(52,true)],[(38,true),(47,true),(53,false)],[(37,false),(47,false),(53,true)],[(38,true),(54,false)],[(38,false),(50,true)],[(39,true),(44,true),(51,false)],[(38,false),(44,false),(51,true)],[(39,true),(45,true),(52,false)],[(38,false),(45,false),(52,true)],[(39,true),(46,true),(53,false)],[(38,false),(46,false),(53,true)],[(39,true),(47,true),(54,false)],[(38,false),(47,false),(54,true)],[(39,true),(55,false)],[(39,false),(51,true)],[(44,true),(52,false)],[(39,false),(44,false),(52,true)],[(45,true),(53,false)],[(39,false),(45,false),(53,true)],[(46,true),(54,false)],[(39,false),(46,false),(54,true)],[(47,true),(55,false)],[(39,false),(47,false),(55,true)],[(17,true),(18,true),(56,false)],[(18,false),(56,true)],[(17,true),(57,false)],[(17,false),(56,true)],[(18,true),(57,false)],[(17,false),(18,false),(57,true)],[(20,true),(23,true),(58,false)],[(23,false),(58,true)],[(20,true),(59,false)],[(20,false),(58,true)],[(23,true),(59,false)],[(20,false),(23,false),(59,true)]]
def block3 : Array (CNF.Clause Nat) :=
#[[(56,true),(58,true),(60,false)],[(58,false),(60,true)],[(56,true),(59,true),(61,false)],[(59,false),(61,true)],[(56,true),(62,false)],[(56,false),(60,true)],[(57,true),(58,true),(61,false)],[(56,false),(58,false),(61,true)],[(57,true),(59,true),(62,false)],[(56,false),(59,false),(62,true)],[(57,true),(63,false)],[(57,false),(61,true)],[(58,true),(62,false)],[(57,false),(58,false),(62,true)],[(59,true),(63,false)],[(57,false),(59,false),(63,true)],[(24,true),(27,true),(64,false)],[(27,false),(64,true)],[(24,true),(65,false)],[(24,false),(64,true)],[(27,true),(65,false)],[(24,false),(27,false),(65,true)],[(29,true),(30,true),(66,false)],[(30,false),(66,true)],[(29,true),(67,false)],[(29,false),(66,true)],[(30,true),(67,false)],[(29,false),(30,false),(67,true)],[(64,true),(66,true),(68,false)],[(66,false),(68,true)],[(64,true),(67,true),(69,false)],[(67,false),(69,true)],[(64,true),(70,false)],[(64,false),(68,true)],[(65,true),(66,true),(69,false)],[(64,false),(66,false),(69,true)],[(65,true),(67,true),(70,false)],[(64,false),(67,false),(70,true)],[(65,true),(71,false)],[(65,false),(69,true)]]
def block4 : Array (CNF.Clause Nat) :=
#[[(66,true),(70,false)],[(65,false),(66,false),(70,true)],[(67,true),(71,false)],[(65,false),(67,false),(71,true)],[(60,true),(68,true),(72,false)],[(68,false),(72,true)],[(60,true),(69,true),(73,false)],[(69,false),(73,true)],[(60,true),(70,true),(74,false)],[(70,false),(74,true)],[(60,true),(71,true),(75,false)],[(71,false),(75,true)],[(60,true),(76,false)],[(60,false),(72,true)],[(61,true),(68,true),(73,false)],[(60,false),(68,false),(73,true)],[(61,true),(69,true),(74,false)],[(60,false),(69,false),(74,true)],[(61,true),(70,true),(75,false)],[(60,false),(70,false),(75,true)],[(61,true),(71,true),(76,false)],[(60,false),(71,false),(76,true)],[(61,true),(77,false)],[(61,false),(73,true)],[(62,true),(68,true),(74,false)],[(61,false),(68,false),(74,true)],[(62,true),(69,true),(75,false)],[(61,false),(69,false),(75,true)],[(62,true),(70,true),(76,false)],[(61,false),(70,false),(76,true)],[(62,true),(71,true),(77,false)],[(61,false),(71,false),(77,true)],[(62,true),(78,false)],[(62,false),(74,true)],[(63,true),(68,true),(75,false)],[(62,false),(68,false),(75,true)],[(63,true),(69,true),(76,false)],[(62,false),(69,false),(76,true)],[(63,true),(70,true),(77,false)],[(62,false),(70,false),(77,true)]]
def block5 : Array (CNF.Clause Nat) :=
#[[(63,true),(71,true),(78,false)],[(62,false),(71,false),(78,true)],[(63,true),(79,false)],[(63,false),(75,true)],[(68,true),(76,false)],[(63,false),(68,false),(76,true)],[(69,true),(77,false)],[(63,false),(69,false),(77,true)],[(70,true),(78,false)],[(63,false),(70,false),(78,true)],[(71,true),(79,false)],[(63,false),(71,false),(79,true)],[(48,true),(72,true),(80,false)],[(72,false),(80,true)],[(48,true),(73,true),(81,false)],[(73,false),(81,true)],[(48,true),(74,true),(82,false)],[(74,false),(82,true)],[(48,true),(75,true),(83,false)],[(75,false),(83,true)],[(48,true),(76,true),(84,false)],[(76,false),(84,true)],[(48,true),(77,true),(85,false)],[(77,false),(85,true)],[(48,true),(78,true),(86,false)],[(78,false),(86,true)],[(48,true),(79,true),(87,false)],[(79,false),(87,true)],[(48,true),(88,false)],[(48,false),(80,true)],[(49,true),(72,true),(81,false)],[(48,false),(72,false),(81,true)],[(49,true),(73,true),(82,false)],[(48,false),(73,false),(82,true)],[(49,true),(74,true),(83,false)],[(48,false),(74,false),(83,true)],[(49,true),(75,true),(84,false)],[(48,false),(75,false),(84,true)],[(49,true),(76,true),(85,false)],[(48,false),(76,false),(85,true)]]
def block6 : Array (CNF.Clause Nat) :=
#[[(49,true),(77,true),(86,false)],[(48,false),(77,false),(86,true)],[(49,true),(78,true),(87,false)],[(48,false),(78,false),(87,true)],[(49,true),(79,true),(88,false)],[(48,false),(79,false),(88,true)],[(49,false),(81,true)],[(50,true),(72,true),(82,false)],[(49,false),(72,false),(82,true)],[(50,true),(73,true),(83,false)],[(49,false),(73,false),(83,true)],[(50,true),(74,true),(84,false)],[(49,false),(74,false),(84,true)],[(50,true),(75,true),(85,false)],[(49,false),(75,false),(85,true)],[(50,true),(76,true),(86,false)],[(49,false),(76,false),(86,true)],[(50,true),(77,true),(87,false)],[(49,false),(77,false),(87,true)],[(50,true),(78,true),(88,false)],[(49,false),(78,false),(88,true)],[(50,false),(82,true)],[(51,true),(72,true),(83,false)],[(50,false),(72,false),(83,true)],[(51,true),(73,true),(84,false)],[(50,false),(73,false),(84,true)],[(51,true),(74,true),(85,false)],[(50,false),(74,false),(85,true)],[(51,true),(75,true),(86,false)],[(50,false),(75,false),(86,true)],[(51,true),(76,true),(87,false)],[(50,false),(76,false),(87,true)],[(51,true),(77,true),(88,false)],[(50,false),(77,false),(88,true)],[(51,false),(83,true)],[(52,true),(72,true),(84,false)],[(51,false),(72,false),(84,true)],[(52,true),(73,true),(85,false)],[(51,false),(73,false),(85,true)],[(52,true),(74,true),(86,false)]]
def block7 : Array (CNF.Clause Nat) :=
#[[(51,false),(74,false),(86,true)],[(52,true),(75,true),(87,false)],[(51,false),(75,false),(87,true)],[(52,true),(76,true),(88,false)],[(51,false),(76,false),(88,true)],[(52,false),(84,true)],[(53,true),(72,true),(85,false)],[(52,false),(72,false),(85,true)],[(53,true),(73,true),(86,false)],[(52,false),(73,false),(86,true)],[(53,true),(74,true),(87,false)],[(52,false),(74,false),(87,true)],[(53,true),(75,true),(88,false)],[(52,false),(75,false),(88,true)],[(53,false),(85,true)],[(54,true),(72,true),(86,false)],[(53,false),(72,false),(86,true)],[(54,true),(73,true),(87,false)],[(53,false),(73,false),(87,true)],[(54,true),(74,true),(88,false)],[(53,false),(74,false),(88,true)],[(54,false),(86,true)],[(55,true),(72,true),(87,false)],[(54,false),(72,false),(87,true)],[(55,true),(73,true),(88,false)],[(54,false),(73,false),(88,true)],[(55,false),(87,true)],[(72,true),(88,false)],[(55,false),(72,false),(88,true)],[(87,true)],[(88,false)],[(1,true),(2,true),(89,false)],[(2,false),(89,true)],[(1,true),(90,false)],[(1,false),(89,true)],[(2,true),(90,false)],[(1,false),(2,false),(90,true)],[(4,true),(7,true),(91,false)],[(7,false),(91,true)],[(4,true),(92,false)]]
def block8 : Array (CNF.Clause Nat) :=
#[[(4,false),(91,true)],[(7,true),(92,false)],[(4,false),(7,false),(92,true)],[(89,true),(91,true),(93,false)],[(91,false),(93,true)],[(89,true),(92,true),(94,false)],[(92,false),(94,true)],[(89,true),(95,false)],[(89,false),(93,true)],[(90,true),(91,true),(94,false)],[(89,false),(91,false),(94,true)],[(90,true),(92,true),(95,false)],[(89,false),(92,false),(95,true)],[(90,true),(96,false)],[(90,false),(94,true)],[(91,true),(95,false)],[(90,false),(91,false),(95,true)],[(92,true),(96,false)],[(90,false),(92,false),(96,true)],[(8,true),(11,true),(97,false)],[(11,false),(97,true)],[(8,true),(98,false)],[(8,false),(97,true)],[(11,true),(98,false)],[(8,false),(11,false),(98,true)],[(13,true),(14,true),(99,false)],[(14,false),(99,true)],[(13,true),(100,false)],[(13,false),(99,true)],[(14,true),(100,false)],[(13,false),(14,false),(100,true)],[(97,true),(99,true),(101,false)],[(99,false),(101,true)],[(97,true),(100,true),(102,false)],[(100,false),(102,true)],[(97,true),(103,false)],[(97,false),(101,true)],[(98,true),(99,true),(102,false)],[(97,false),(99,false),(102,true)],[(98,true),(100,true),(103,false)]]
def block9 : Array (CNF.Clause Nat) :=
#[[(97,false),(100,false),(103,true)],[(98,true),(104,false)],[(98,false),(102,true)],[(99,true),(103,false)],[(98,false),(99,false),(103,true)],[(100,true),(104,false)],[(98,false),(100,false),(104,true)],[(93,true),(101,true),(105,false)],[(101,false),(105,true)],[(93,true),(102,true),(106,false)],[(102,false),(106,true)],[(93,true),(103,true),(107,false)],[(103,false),(107,true)],[(93,true),(104,true),(108,false)],[(104,false),(108,true)],[(93,true),(109,false)],[(93,false),(105,true)],[(94,true),(101,true),(106,false)],[(93,false),(101,false),(106,true)],[(94,true),(102,true),(107,false)],[(93,false),(102,false),(107,true)],[(94,true),(103,true),(108,false)],[(93,false),(103,false),(108,true)],[(94,true),(104,true),(109,false)],[(93,false),(104,false),(109,true)],[(94,true),(110,false)],[(94,false),(106,true)],[(95,true),(101,true),(107,false)],[(94,false),(101,false),(107,true)],[(95,true),(102,true),(108,false)],[(94,false),(102,false),(108,true)],[(95,true),(103,true),(109,false)],[(94,false),(103,false),(109,true)],[(95,true),(104,true),(110,false)],[(94,false),(104,false),(110,true)],[(95,true),(111,false)],[(95,false),(107,true)],[(96,true),(101,true),(108,false)],[(95,false),(101,false),(108,true)],[(96,true),(102,true),(109,false)]]
def block10 : Array (CNF.Clause Nat) :=
#[[(95,false),(102,false),(109,true)],[(96,true),(103,true),(110,false)],[(95,false),(103,false),(110,true)],[(96,true),(104,true),(111,false)],[(95,false),(104,false),(111,true)],[(96,true),(112,false)],[(96,false),(108,true)],[(101,true),(109,false)],[(96,false),(101,false),(109,true)],[(102,true),(110,false)],[(96,false),(102,false),(110,true)],[(103,true),(111,false)],[(96,false),(103,false),(111,true)],[(104,true),(112,false)],[(96,false),(104,false),(112,true)],[(16,true),(19,true),(113,false)],[(19,false),(113,true)],[(16,true),(114,false)],[(16,false),(113,true)],[(19,true),(114,false)],[(16,false),(19,false),(114,true)],[(21,true),(22,true),(115,false)],[(22,false),(115,true)],[(21,true),(116,false)],[(21,false),(115,true)],[(22,true),(116,false)],[(21,false),(22,false),(116,true)],[(113,true),(115,true),(117,false)],[(115,false),(117,true)],[(113,true),(116,true),(118,false)],[(116,false),(118,true)],[(113,true),(119,false)],[(113,false),(117,true)],[(114,true),(115,true),(118,false)],[(113,false),(115,false),(118,true)],[(114,true),(116,true),(119,false)],[(113,false),(116,false),(119,true)],[(114,true),(120,false)],[(114,false),(118,true)],[(115,true),(119,false)]]
def block11 : Array (CNF.Clause Nat) :=
#[[(114,false),(115,false),(119,true)],[(116,true),(120,false)],[(114,false),(116,false),(120,true)],[(25,true),(26,true),(121,false)],[(26,false),(121,true)],[(25,true),(122,false)],[(25,false),(121,true)],[(26,true),(122,false)],[(25,false),(26,false),(122,true)],[(28,true),(31,true),(123,false)],[(31,false),(123,true)],[(28,true),(124,false)],[(28,false),(123,true)],[(31,true),(124,false)],[(28,false),(31,false),(124,true)],[(121,true),(123,true),(125,false)],[(123,false),(125,true)],[(121,true),(124,true),(126,false)],[(124,false),(126,true)],[(121,true),(127,false)],[(121,false),(125,true)],[(122,true),(123,true),(126,false)],[(121,false),(123,false),(126,true)],[(122,true),(124,true),(127,false)],[(121,false),(124,false),(127,true)],[(122,true),(128,false)],[(122,false),(126,true)],[(123,true),(127,false)],[(122,false),(123,false),(127,true)],[(124,true),(128,false)],[(122,false),(124,false),(128,true)],[(117,true),(125,true),(129,false)],[(125,false),(129,true)],[(117,true),(126,true),(130,false)],[(126,false),(130,true)],[(117,true),(127,true),(131,false)],[(127,false),(131,true)],[(117,true),(128,true),(132,false)],[(128,false),(132,true)],[(117,true),(133,false)]]
def block12 : Array (CNF.Clause Nat) :=
#[[(117,false),(129,true)],[(118,true),(125,true),(130,false)],[(117,false),(125,false),(130,true)],[(118,true),(126,true),(131,false)],[(117,false),(126,false),(131,true)],[(118,true),(127,true),(132,false)],[(117,false),(127,false),(132,true)],[(118,true),(128,true),(133,false)],[(117,false),(128,false),(133,true)],[(118,true),(134,false)],[(118,false),(130,true)],[(119,true),(125,true),(131,false)],[(118,false),(125,false),(131,true)],[(119,true),(126,true),(132,false)],[(118,false),(126,false),(132,true)],[(119,true),(127,true),(133,false)],[(118,false),(127,false),(133,true)],[(119,true),(128,true),(134,false)],[(118,false),(128,false),(134,true)],[(119,true),(135,false)],[(119,false),(131,true)],[(120,true),(125,true),(132,false)],[(119,false),(125,false),(132,true)],[(120,true),(126,true),(133,false)],[(119,false),(126,false),(133,true)],[(120,true),(127,true),(134,false)],[(119,false),(127,false),(134,true)],[(120,true),(128,true),(135,false)],[(119,false),(128,false),(135,true)],[(120,true),(136,false)],[(120,false),(132,true)],[(125,true),(133,false)],[(120,false),(125,false),(133,true)],[(126,true),(134,false)],[(120,false),(126,false),(134,true)],[(127,true),(135,false)],[(120,false),(127,false),(135,true)],[(128,true),(136,false)],[(120,false),(128,false),(136,true)],[(105,true),(129,true),(137,false)]]
def block13 : Array (CNF.Clause Nat) :=
#[[(129,false),(137,true)],[(105,true),(130,true),(138,false)],[(130,false),(138,true)],[(105,true),(131,true),(139,false)],[(131,false),(139,true)],[(105,true),(132,true),(140,false)],[(132,false),(140,true)],[(105,true),(133,true),(141,false)],[(133,false),(141,true)],[(105,true),(134,true),(142,false)],[(134,false),(142,true)],[(105,true),(135,true),(143,false)],[(135,false),(143,true)],[(105,true),(136,true),(144,false)],[(136,false),(144,true)],[(105,false),(137,true)],[(106,true),(129,true),(138,false)],[(105,false),(129,false),(138,true)],[(106,true),(130,true),(139,false)],[(105,false),(130,false),(139,true)],[(106,true),(131,true),(140,false)],[(105,false),(131,false),(140,true)],[(106,true),(132,true),(141,false)],[(105,false),(132,false),(141,true)],[(106,true),(133,true),(142,false)],[(105,false),(133,false),(142,true)],[(106,true),(134,true),(143,false)],[(105,false),(134,false),(143,true)],[(106,true),(135,true),(144,false)],[(105,false),(135,false),(144,true)],[(106,false),(138,true)],[(107,true),(129,true),(139,false)],[(106,false),(129,false),(139,true)],[(107,true),(130,true),(140,false)],[(106,false),(130,false),(140,true)],[(107,true),(131,true),(141,false)],[(106,false),(131,false),(141,true)],[(107,true),(132,true),(142,false)],[(106,false),(132,false),(142,true)],[(107,true),(133,true),(143,false)]]
def block14 : Array (CNF.Clause Nat) :=
#[[(106,false),(133,false),(143,true)],[(107,true),(134,true),(144,false)],[(106,false),(134,false),(144,true)],[(107,false),(139,true)],[(108,true),(129,true),(140,false)],[(107,false),(129,false),(140,true)],[(108,true),(130,true),(141,false)],[(107,false),(130,false),(141,true)],[(108,true),(131,true),(142,false)],[(107,false),(131,false),(142,true)],[(108,true),(132,true),(143,false)],[(107,false),(132,false),(143,true)],[(108,true),(133,true),(144,false)],[(107,false),(133,false),(144,true)],[(108,false),(140,true)],[(109,true),(129,true),(141,false)],[(108,false),(129,false),(141,true)],[(109,true),(130,true),(142,false)],[(108,false),(130,false),(142,true)],[(109,true),(131,true),(143,false)],[(108,false),(131,false),(143,true)],[(109,true),(132,true),(144,false)],[(108,false),(132,false),(144,true)],[(109,false),(141,true)],[(110,true),(129,true),(142,false)],[(109,false),(129,false),(142,true)],[(110,true),(130,true),(143,false)],[(109,false),(130,false),(143,true)],[(110,true),(131,true),(144,false)],[(109,false),(131,false),(144,true)],[(110,false),(142,true)],[(111,true),(129,true),(143,false)],[(110,false),(129,false),(143,true)],[(111,true),(130,true),(144,false)],[(110,false),(130,false),(144,true)],[(111,false),(143,true)],[(112,true),(129,true),(144,false)],[(111,false),(129,false),(144,true)],[(112,false),(144,true)],[(143,true)]]
def block15 : Array (CNF.Clause Nat) :=
#[[(144,false)],[(150,false),(156,false)],[(150,false),(167,false)],[(150,false),(188,false)],[(150,false),(229,false)],[(156,false),(167,false)],[(156,false),(188,false)],[(156,false),(229,false)],[(167,false),(188,false)],[(167,false),(229,false)],[(188,false),(229,false)],[(145,false),(146,false)],[(145,false),(147,false)],[(145,false),(148,false)],[(145,false),(149,false)],[(146,false),(147,false)],[(146,false),(148,false)],[(146,false),(149,false)],[(147,false),(148,false)],[(147,false),(149,false)],[(148,false),(149,false)],[(150,false)],[(156,false)],[(167,false)],[(188,false)],[(229,false)],[(145,false),(0,true)],[(145,false),(1,true)],[(0,false),(1,false),(145,true),(150,true)],[(145,false),(150,false)],[(146,false),(0,true)],[(146,false),(2,true)],[(0,false),(2,false),(146,true),(156,true)],[(146,false),(156,false)],[(147,false),(0,true)],[(147,false),(4,true)],[(0,false),(4,false),(147,true),(167,true)],[(147,false),(167,false)],[(148,false),(0,true)],[(148,false),(8,true)]]
def block16 : Array (CNF.Clause Nat) :=
#[[(0,false),(8,false),(148,true),(188,true)],[(148,false),(188,false)],[(149,false),(0,true)],[(149,false),(16,true)],[(0,false),(16,false),(149,true),(229,true)],[(149,false),(229,false)],[(0,false),(1,false),(2,false),(4,false)],[(0,false),(1,false),(2,false),(8,false)],[(0,false),(1,false),(2,false),(16,false)],[(0,false),(1,false),(4,false),(8,false)],[(0,false),(1,false),(4,false),(16,false)],[(0,false),(1,false),(8,false),(16,false)],[(0,false),(2,false),(4,false),(8,false)],[(0,false),(2,false),(4,false),(16,false)],[(0,false),(2,false),(8,false),(16,false)],[(0,false),(4,false),(8,false),(16,false)],[(145,false),(161,false)],[(145,false),(172,false)],[(145,false),(193,false)],[(145,false),(234,false)],[(161,false),(172,false)],[(161,false),(193,false)],[(161,false),(234,false)],[(172,false),(193,false)],[(172,false),(234,false)],[(193,false),(234,false)],[(150,false),(151,false)],[(150,false),(152,false)],[(150,false),(153,false)],[(150,false),(154,false)],[(151,false),(152,false)],[(151,false),(153,false)],[(151,false),(154,false)],[(152,false),(153,false)],[(152,false),(154,false)],[(153,false),(154,false)],[(1,false),(145,true),(161,true),(172,true),(193,true),(234,true)],[(150,false),(1,true)],[(150,false),(0,true)],[(151,false),(1,true)]]
def block17 : Array (CNF.Clause Nat) :=
#[[(151,false),(3,true)],[(1,false),(3,false),(151,true),(161,true)],[(151,false),(161,false)],[(152,false),(1,true)],[(152,false),(5,true)],[(1,false),(5,false),(152,true),(172,true)],[(152,false),(172,false)],[(153,false),(1,true)],[(153,false),(9,true)],[(1,false),(9,false),(153,true),(193,true)],[(153,false),(193,false)],[(154,false),(1,true)],[(154,false),(17,true)],[(1,false),(17,false),(154,true),(234,true)],[(154,false),(234,false)],[(1,false),(0,false),(3,false),(5,false)],[(1,false),(0,false),(3,false),(9,false)],[(1,false),(0,false),(3,false),(17,false)],[(1,false),(0,false),(5,false),(9,false)],[(1,false),(0,false),(5,false),(17,false)],[(1,false),(0,false),(9,false),(17,false)],[(1,false),(3,false),(5,false),(9,false)],[(1,false),(3,false),(5,false),(17,false)],[(1,false),(3,false),(9,false),(17,false)],[(1,false),(5,false),(9,false),(17,false)],[(160,false),(146,false)],[(160,false),(177,false)],[(160,false),(198,false)],[(160,false),(239,false)],[(146,false),(177,false)],[(146,false),(198,false)],[(146,false),(239,false)],[(177,false),(198,false)],[(177,false),(239,false)],[(198,false),(239,false)],[(155,false),(156,false)],[(155,false),(157,false)],[(155,false),(158,false)],[(155,false),(159,false)],[(156,false),(157,false)]]
def block18 : Array (CNF.Clause Nat) :=
#[[(156,false),(158,false)],[(156,false),(159,false)],[(157,false),(158,false)],[(157,false),(159,false)],[(158,false),(159,false)],[(2,false),(160,true),(146,true),(177,true),(198,true),(239,true)],[(155,false),(2,true)],[(155,false),(3,true)],[(2,false),(3,false),(155,true),(160,true)],[(155,false),(160,false)],[(156,false),(2,true)],[(156,false),(0,true)],[(157,false),(2,true)],[(157,false),(6,true)],[(2,false),(6,false),(157,true),(177,true)],[(157,false),(177,false)],[(158,false),(2,true)],[(158,false),(10,true)],[(2,false),(10,false),(158,true),(198,true)],[(158,false),(198,false)],[(159,false),(2,true)],[(159,false),(18,true)],[(2,false),(18,false),(159,true),(239,true)],[(159,false),(239,false)],[(2,false),(3,false),(0,false),(6,false)],[(2,false),(3,false),(0,false),(10,false)],[(2,false),(3,false),(0,false),(18,false)],[(2,false),(3,false),(6,false),(10,false)],[(2,false),(3,false),(6,false),(18,false)],[(2,false),(3,false),(10,false),(18,false)],[(2,false),(0,false),(6,false),(10,false)],[(2,false),(0,false),(6,false),(18,false)],[(2,false),(0,false),(10,false),(18,false)],[(2,false),(6,false),(10,false),(18,false)],[(155,false),(151,false)],[(155,false),(182,false)],[(155,false),(203,false)],[(155,false),(244,false)],[(151,false),(182,false)],[(151,false),(203,false)]]
def block19 : Array (CNF.Clause Nat) :=
#[[(151,false),(244,false)],[(182,false),(203,false)],[(182,false),(244,false)],[(203,false),(244,false)],[(160,false),(161,false)],[(160,false),(162,false)],[(160,false),(163,false)],[(160,false),(164,false)],[(161,false),(162,false)],[(161,false),(163,false)],[(161,false),(164,false)],[(162,false),(163,false)],[(162,false),(164,false)],[(163,false),(164,false)],[(3,false),(155,true),(151,true),(182,true),(203,true),(244,true)],[(160,false),(3,true)],[(160,false),(2,true)],[(161,false),(3,true)],[(161,false),(1,true)],[(162,false),(3,true)],[(162,false),(7,true)],[(3,false),(7,false),(162,true),(182,true)],[(162,false),(182,false)],[(163,false),(3,true)],[(163,false),(11,true)],[(3,false),(11,false),(163,true),(203,true)],[(163,false),(203,false)],[(164,false),(3,true)],[(164,false),(19,true)],[(3,false),(19,false),(164,true),(244,true)],[(164,false),(244,false)],[(3,false),(2,false),(1,false),(7,false)],[(3,false),(2,false),(1,false),(11,false)],[(3,false),(2,false),(1,false),(19,false)],[(3,false),(2,false),(7,false),(11,false)],[(3,false),(2,false),(7,false),(19,false)],[(3,false),(2,false),(11,false),(19,false)],[(3,false),(1,false),(7,false),(11,false)],[(3,false),(1,false),(7,false),(19,false)],[(3,false),(1,false),(11,false),(19,false)]]
def block20 : Array (CNF.Clause Nat) :=
#[[(3,false),(7,false),(11,false),(19,false)],[(170,false),(176,false)],[(170,false),(147,false)],[(170,false),(208,false)],[(170,false),(249,false)],[(176,false),(147,false)],[(176,false),(208,false)],[(176,false),(249,false)],[(147,false),(208,false)],[(147,false),(249,false)],[(208,false),(249,false)],[(165,false),(166,false)],[(165,false),(167,false)],[(165,false),(168,false)],[(165,false),(169,false)],[(166,false),(167,false)],[(166,false),(168,false)],[(166,false),(169,false)],[(167,false),(168,false)],[(167,false),(169,false)],[(168,false),(169,false)],[(4,false),(170,true),(176,true),(147,true),(208,true),(249,true)],[(165,false),(4,true)],[(165,false),(5,true)],[(4,false),(5,false),(165,true),(170,true)],[(165,false),(170,false)],[(166,false),(4,true)],[(166,false),(6,true)],[(4,false),(6,false),(166,true),(176,true)],[(166,false),(176,false)],[(167,false),(4,true)],[(167,false),(0,true)],[(168,false),(4,true)],[(168,false),(12,true)],[(4,false),(12,false),(168,true),(208,true)],[(168,false),(208,false)],[(169,false),(4,true)],[(169,false),(20,true)],[(4,false),(20,false),(169,true),(249,true)],[(169,false),(249,false)]]
def block21 : Array (CNF.Clause Nat) :=
#[[(4,false),(5,false),(6,false),(0,false)],[(4,false),(5,false),(6,false),(12,false)],[(4,false),(5,false),(6,false),(20,false)],[(4,false),(5,false),(0,false),(12,false)],[(4,false),(5,false),(0,false),(20,false)],[(4,false),(5,false),(12,false),(20,false)],[(4,false),(6,false),(0,false),(12,false)],[(4,false),(6,false),(0,false),(20,false)],[(4,false),(6,false),(12,false),(20,false)],[(4,false),(0,false),(12,false),(20,false)],[(165,false),(181,false)],[(165,false),(152,false)],[(165,false),(213,false)],[(165,false),(254,false)],[(181,false),(152,false)],[(181,false),(213,false)],[(181,false),(254,false)],[(152,false),(213,false)],[(152,false),(254,false)],[(213,false),(254,false)],[(170,false),(171,false)],[(170,false),(172,false)],[(170,false),(173,false)],[(170,false),(174,false)],[(171,false),(172,false)],[(171,false),(173,false)],[(171,false),(174,false)],[(172,false),(173,false)],[(172,false),(174,false)],[(173,false),(174,false)],[(5,false),(165,true),(181,true),(152,true),(213,true),(254,true)],[(170,false),(5,true)],[(170,false),(4,true)],[(171,false),(5,true)],[(171,false),(7,true)],[(5,false),(7,false),(171,true),(181,true)],[(171,false),(181,false)],[(172,false),(5,true)],[(172,false),(1,true)],[(173,false),(5,true)]]
def block22 : Array (CNF.Clause Nat) :=
#[[(173,false),(13,true)],[(5,false),(13,false),(173,true),(213,true)],[(173,false),(213,false)],[(174,false),(5,true)],[(174,false),(21,true)],[(5,false),(21,false),(174,true),(254,true)],[(174,false),(254,false)],[(5,false),(4,false),(7,false),(1,false)],[(5,false),(4,false),(7,false),(13,false)],[(5,false),(4,false),(7,false),(21,false)],[(5,false),(4,false),(1,false),(13,false)],[(5,false),(4,false),(1,false),(21,false)],[(5,false),(4,false),(13,false),(21,false)],[(5,false),(7,false),(1,false),(13,false)],[(5,false),(7,false),(1,false),(21,false)],[(5,false),(7,false),(13,false),(21,false)],[(5,false),(1,false),(13,false),(21,false)],[(180,false),(166,false)],[(180,false),(157,false)],[(180,false),(218,false)],[(180,false),(259,false)],[(166,false),(157,false)],[(166,false),(218,false)],[(166,false),(259,false)],[(157,false),(218,false)],[(157,false),(259,false)],[(218,false),(259,false)],[(175,false),(176,false)],[(175,false),(177,false)],[(175,false),(178,false)],[(175,false),(179,false)],[(176,false),(177,false)],[(176,false),(178,false)],[(176,false),(179,false)],[(177,false),(178,false)],[(177,false),(179,false)],[(178,false),(179,false)],[(6,false),(180,true),(166,true),(157,true),(218,true),(259,true)],[(175,false),(6,true)],[(175,false),(7,true)]]
def block23 : Array (CNF.Clause Nat) :=
#[[(6,false),(7,false),(175,true),(180,true)],[(175,false),(180,false)],[(176,false),(6,true)],[(176,false),(4,true)],[(177,false),(6,true)],[(177,false),(2,true)],[(178,false),(6,true)],[(178,false),(14,true)],[(6,false),(14,false),(178,true),(218,true)],[(178,false),(218,false)],[(179,false),(6,true)],[(179,false),(22,true)],[(6,false),(22,false),(179,true),(259,true)],[(179,false),(259,false)],[(6,false),(7,false),(4,false),(2,false)],[(6,false),(7,false),(4,false),(14,false)],[(6,false),(7,false),(4,false),(22,false)],[(6,false),(7,false),(2,false),(14,false)],[(6,false),(7,false),(2,false),(22,false)],[(6,false),(7,false),(14,false),(22,false)],[(6,false),(4,false),(2,false),(14,false)],[(6,false),(4,false),(2,false),(22,false)],[(6,false),(4,false),(14,false),(22,false)],[(6,false),(2,false),(14,false),(22,false)],[(175,false),(171,false)],[(175,false),(162,false)],[(175,false),(223,false)],[(175,false),(264,false)],[(171,false),(162,false)],[(171,false),(223,false)],[(171,false),(264,false)],[(162,false),(223,false)],[(162,false),(264,false)],[(223,false),(264,false)],[(180,false),(181,false)],[(180,false),(182,false)],[(180,false),(183,false)],[(180,false),(184,false)],[(181,false),(182,false)],[(181,false),(183,false)]]
def block24 : Array (CNF.Clause Nat) :=
#[[(181,false),(184,false)],[(182,false),(183,false)],[(182,false),(184,false)],[(183,false),(184,false)],[(7,false),(175,true),(171,true),(162,true),(223,true),(264,true)],[(180,false),(7,true)],[(180,false),(6,true)],[(181,false),(7,true)],[(181,false),(5,true)],[(182,false),(7,true)],[(182,false),(3,true)],[(183,false),(7,true)],[(183,false),(15,true)],[(7,false),(15,false),(183,true),(223,true)],[(183,false),(223,false)],[(184,false),(7,true)],[(184,false),(23,true)],[(7,false),(23,false),(184,true),(264,true)],[(184,false),(264,false)],[(7,false),(6,false),(5,false),(3,false)],[(7,false),(6,false),(5,false),(15,false)],[(7,false),(6,false),(5,false),(23,false)],[(7,false),(6,false),(3,false),(15,false)],[(7,false),(6,false),(3,false),(23,false)],[(7,false),(6,false),(15,false),(23,false)],[(7,false),(5,false),(3,false),(15,false)],[(7,false),(5,false),(3,false),(23,false)],[(7,false),(5,false),(15,false),(23,false)],[(7,false),(3,false),(15,false),(23,false)],[(190,false),(196,false)],[(190,false),(207,false)],[(190,false),(148,false)],[(190,false),(269,false)],[(196,false),(207,false)],[(196,false),(148,false)],[(196,false),(269,false)],[(207,false),(148,false)],[(207,false),(269,false)],[(148,false),(269,false)],[(185,false),(186,false)]]
def block25 : Array (CNF.Clause Nat) :=
#[[(185,false),(187,false)],[(185,false),(188,false)],[(185,false),(189,false)],[(186,false),(187,false)],[(186,false),(188,false)],[(186,false),(189,false)],[(187,false),(188,false)],[(187,false),(189,false)],[(188,false),(189,false)],[(8,false),(190,true),(196,true),(207,true),(148,true),(269,true)],[(185,false),(8,true)],[(185,false),(9,true)],[(8,false),(9,false),(185,true),(190,true)],[(185,false),(190,false)],[(186,false),(8,true)],[(186,false),(10,true)],[(8,false),(10,false),(186,true),(196,true)],[(186,false),(196,false)],[(187,false),(8,true)],[(187,false),(12,true)],[(8,false),(12,false),(187,true),(207,true)],[(187,false),(207,false)],[(188,false),(8,true)],[(188,false),(0,true)],[(189,false),(8,true)],[(189,false),(24,true)],[(8,false),(24,false),(189,true),(269,true)],[(189,false),(269,false)],[(8,false),(9,false),(10,false),(12,false)],[(8,false),(9,false),(10,false),(0,false)],[(8,false),(9,false),(10,false),(24,false)],[(8,false),(9,false),(12,false),(0,false)],[(8,false),(9,false),(12,false),(24,false)],[(8,false),(9,false),(0,false),(24,false)],[(8,false),(10,false),(12,false),(0,false)],[(8,false),(10,false),(12,false),(24,false)],[(8,false),(10,false),(0,false),(24,false)],[(8,false),(12,false),(0,false),(24,false)],[(185,false),(201,false)],[(185,false),(212,false)]]
def block26 : Array (CNF.Clause Nat) :=
#[[(185,false),(153,false)],[(185,false),(274,false)],[(201,false),(212,false)],[(201,false),(153,false)],[(201,false),(274,false)],[(212,false),(153,false)],[(212,false),(274,false)],[(153,false),(274,false)],[(190,false),(191,false)],[(190,false),(192,false)],[(190,false),(193,false)],[(190,false),(194,false)],[(191,false),(192,false)],[(191,false),(193,false)],[(191,false),(194,false)],[(192,false),(193,false)],[(192,false),(194,false)],[(193,false),(194,false)],[(9,false),(185,true),(201,true),(212,true),(153,true),(274,true)],[(190,false),(9,true)],[(190,false),(8,true)],[(191,false),(9,true)],[(191,false),(11,true)],[(9,false),(11,false),(191,true),(201,true)],[(191,false),(201,false)],[(192,false),(9,true)],[(192,false),(13,true)],[(9,false),(13,false),(192,true),(212,true)],[(192,false),(212,false)],[(193,false),(9,true)],[(193,false),(1,true)],[(194,false),(9,true)],[(194,false),(25,true)],[(9,false),(25,false),(194,true),(274,true)],[(194,false),(274,false)],[(9,false),(8,false),(11,false),(13,false)],[(9,false),(8,false),(11,false),(1,false)],[(9,false),(8,false),(11,false),(25,false)],[(9,false),(8,false),(13,false),(1,false)],[(9,false),(8,false),(13,false),(25,false)]]
def block27 : Array (CNF.Clause Nat) :=
#[[(9,false),(8,false),(1,false),(25,false)],[(9,false),(11,false),(13,false),(1,false)],[(9,false),(11,false),(13,false),(25,false)],[(9,false),(11,false),(1,false),(25,false)],[(9,false),(13,false),(1,false),(25,false)],[(200,false),(186,false)],[(200,false),(217,false)],[(200,false),(158,false)],[(200,false),(279,false)],[(186,false),(217,false)],[(186,false),(158,false)],[(186,false),(279,false)],[(217,false),(158,false)],[(217,false),(279,false)],[(158,false),(279,false)],[(195,false),(196,false)],[(195,false),(197,false)],[(195,false),(198,false)],[(195,false),(199,false)],[(196,false),(197,false)],[(196,false),(198,false)],[(196,false),(199,false)],[(197,false),(198,false)],[(197,false),(199,false)],[(198,false),(199,false)],[(10,false),(200,true),(186,true),(217,true),(158,true),(279,true)],[(195,false),(10,true)],[(195,false),(11,true)],[(10,false),(11,false),(195,true),(200,true)],[(195,false),(200,false)],[(196,false),(10,true)],[(196,false),(8,true)],[(197,false),(10,true)],[(197,false),(14,true)],[(10,false),(14,false),(197,true),(217,true)],[(197,false),(217,false)],[(198,false),(10,true)],[(198,false),(2,true)],[(199,false),(10,true)],[(199,false),(26,true)]]
def block28 : Array (CNF.Clause Nat) :=
#[[(10,false),(26,false),(199,true),(279,true)],[(199,false),(279,false)],[(10,false),(11,false),(8,false),(14,false)],[(10,false),(11,false),(8,false),(2,false)],[(10,false),(11,false),(8,false),(26,false)],[(10,false),(11,false),(14,false),(2,false)],[(10,false),(11,false),(14,false),(26,false)],[(10,false),(11,false),(2,false),(26,false)],[(10,false),(8,false),(14,false),(2,false)],[(10,false),(8,false),(14,false),(26,false)],[(10,false),(8,false),(2,false),(26,false)],[(10,false),(14,false),(2,false),(26,false)],[(195,false),(191,false)],[(195,false),(222,false)],[(195,false),(163,false)],[(195,false),(284,false)],[(191,false),(222,false)],[(191,false),(163,false)],[(191,false),(284,false)],[(222,false),(163,false)],[(222,false),(284,false)],[(163,false),(284,false)],[(200,false),(201,false)],[(200,false),(202,false)],[(200,false),(203,false)],[(200,false),(204,false)],[(201,false),(202,false)],[(201,false),(203,false)],[(201,false),(204,false)],[(202,false),(203,false)],[(202,false),(204,false)],[(203,false),(204,false)],[(11,false),(195,true),(191,true),(222,true),(163,true),(284,true)],[(200,false),(11,true)],[(200,false),(10,true)],[(201,false),(11,true)],[(201,false),(9,true)],[(202,false),(11,true)],[(202,false),(15,true)],[(11,false),(15,false),(202,true),(222,true)]]
def block29 : Array (CNF.Clause Nat) :=
#[[(202,false),(222,false)],[(203,false),(11,true)],[(203,false),(3,true)],[(204,false),(11,true)],[(204,false),(27,true)],[(11,false),(27,false),(204,true),(284,true)],[(204,false),(284,false)],[(11,false),(10,false),(9,false),(15,false)],[(11,false),(10,false),(9,false),(3,false)],[(11,false),(10,false),(9,false),(27,false)],[(11,false),(10,false),(15,false),(3,false)],[(11,false),(10,false),(15,false),(27,false)],[(11,false),(10,false),(3,false),(27,false)],[(11,false),(9,false),(15,false),(3,false)],[(11,false),(9,false),(15,false),(27,false)],[(11,false),(9,false),(3,false),(27,false)],[(11,false),(15,false),(3,false),(27,false)],[(210,false),(216,false)],[(210,false),(187,false)],[(210,false),(168,false)],[(210,false),(289,false)],[(216,false),(187,false)],[(216,false),(168,false)],[(216,false),(289,false)],[(187,false),(168,false)],[(187,false),(289,false)],[(168,false),(289,false)],[(205,false),(206,false)],[(205,false),(207,false)],[(205,false),(208,false)],[(205,false),(209,false)],[(206,false),(207,false)],[(206,false),(208,false)],[(206,false),(209,false)],[(207,false),(208,false)],[(207,false),(209,false)],[(208,false),(209,false)],[(12,false),(210,true),(216,true),(187,true),(168,true),(289,true)],[(205,false),(12,true)],[(205,false),(13,true)]]
def block30 : Array (CNF.Clause Nat) :=
#[[(12,false),(13,false),(205,true),(210,true)],[(205,false),(210,false)],[(206,false),(12,true)],[(206,false),(14,true)],[(12,false),(14,false),(206,true),(216,true)],[(206,false),(216,false)],[(207,false),(12,true)],[(207,false),(8,true)],[(208,false),(12,true)],[(208,false),(4,true)],[(209,false),(12,true)],[(209,false),(28,true)],[(12,false),(28,false),(209,true),(289,true)],[(209,false),(289,false)],[(12,false),(13,false),(14,false),(8,false)],[(12,false),(13,false),(14,false),(4,false)],[(12,false),(13,false),(14,false),(28,false)],[(12,false),(13,false),(8,false),(4,false)],[(12,false),(13,false),(8,false),(28,false)],[(12,false),(13,false),(4,false),(28,false)],[(12,false),(14,false),(8,false),(4,false)],[(12,false),(14,false),(8,false),(28,false)],[(12,false),(14,false),(4,false),(28,false)],[(12,false),(8,false),(4,false),(28,false)],[(205,false),(221,false)],[(205,false),(192,false)],[(205,false),(173,false)],[(205,false),(294,false)],[(221,false),(192,false)],[(221,false),(173,false)],[(221,false),(294,false)],[(192,false),(173,false)],[(192,false),(294,false)],[(173,false),(294,false)],[(210,false),(211,false)],[(210,false),(212,false)],[(210,false),(213,false)],[(210,false),(214,false)],[(211,false),(212,false)],[(211,false),(213,false)]]
def block31 : Array (CNF.Clause Nat) :=
#[[(211,false),(214,false)],[(212,false),(213,false)],[(212,false),(214,false)],[(213,false),(214,false)],[(13,false),(205,true),(221,true),(192,true),(173,true),(294,true)],[(210,false),(13,true)],[(210,false),(12,true)],[(211,false),(13,true)],[(211,false),(15,true)],[(13,false),(15,false),(211,true),(221,true)],[(211,false),(221,false)],[(212,false),(13,true)],[(212,false),(9,true)],[(213,false),(13,true)],[(213,false),(5,true)],[(214,false),(13,true)],[(214,false),(29,true)],[(13,false),(29,false),(214,true),(294,true)],[(214,false),(294,false)],[(13,false),(12,false),(15,false),(9,false)],[(13,false),(12,false),(15,false),(5,false)],[(13,false),(12,false),(15,false),(29,false)],[(13,false),(12,false),(9,false),(5,false)],[(13,false),(12,false),(9,false),(29,false)],[(13,false),(12,false),(5,false),(29,false)],[(13,false),(15,false),(9,false),(5,false)],[(13,false),(15,false),(9,false),(29,false)],[(13,false),(15,false),(5,false),(29,false)],[(13,false),(9,false),(5,false),(29,false)],[(220,false),(206,false)],[(220,false),(197,false)],[(220,false),(178,false)],[(220,false),(299,false)],[(206,false),(197,false)],[(206,false),(178,false)],[(206,false),(299,false)],[(197,false),(178,false)],[(197,false),(299,false)],[(178,false),(299,false)],[(215,false),(216,false)]]
def block32 : Array (CNF.Clause Nat) :=
#[[(215,false),(217,false)],[(215,false),(218,false)],[(215,false),(219,false)],[(216,false),(217,false)],[(216,false),(218,false)],[(216,false),(219,false)],[(217,false),(218,false)],[(217,false),(219,false)],[(218,false),(219,false)],[(14,false),(220,true),(206,true),(197,true),(178,true),(299,true)],[(215,false),(14,true)],[(215,false),(15,true)],[(14,false),(15,false),(215,true),(220,true)],[(215,false),(220,false)],[(216,false),(14,true)],[(216,false),(12,true)],[(217,false),(14,true)],[(217,false),(10,true)],[(218,false),(14,true)],[(218,false),(6,true)],[(219,false),(14,true)],[(219,false),(30,true)],[(14,false),(30,false),(219,true),(299,true)],[(219,false),(299,false)],[(14,false),(15,false),(12,false),(10,false)],[(14,false),(15,false),(12,false),(6,false)],[(14,false),(15,false),(12,false),(30,false)],[(14,false),(15,false),(10,false),(6,false)],[(14,false),(15,false),(10,false),(30,false)],[(14,false),(15,false),(6,false),(30,false)],[(14,false),(12,false),(10,false),(6,false)],[(14,false),(12,false),(10,false),(30,false)],[(14,false),(12,false),(6,false),(30,false)],[(14,false),(10,false),(6,false),(30,false)],[(215,false),(211,false)],[(215,false),(202,false)],[(215,false),(183,false)],[(215,false),(304,false)],[(211,false),(202,false)],[(211,false),(183,false)]]
def block33 : Array (CNF.Clause Nat) :=
#[[(211,false),(304,false)],[(202,false),(183,false)],[(202,false),(304,false)],[(183,false),(304,false)],[(220,false),(221,false)],[(220,false),(222,false)],[(220,false),(223,false)],[(220,false),(224,false)],[(221,false),(222,false)],[(221,false),(223,false)],[(221,false),(224,false)],[(222,false),(223,false)],[(222,false),(224,false)],[(223,false),(224,false)],[(15,false),(215,true),(211,true),(202,true),(183,true),(304,true)],[(220,false),(15,true)],[(220,false),(14,true)],[(221,false),(15,true)],[(221,false),(13,true)],[(222,false),(15,true)],[(222,false),(11,true)],[(223,false),(15,true)],[(223,false),(7,true)],[(224,false),(15,true)],[(224,false),(31,true)],[(15,false),(31,false),(224,true),(304,true)],[(224,false),(304,false)],[(15,false),(14,false),(13,false),(11,false)],[(15,false),(14,false),(13,false),(7,false)],[(15,false),(14,false),(13,false),(31,false)],[(15,false),(14,false),(11,false),(7,false)],[(15,false),(14,false),(11,false),(31,false)],[(15,false),(14,false),(7,false),(31,false)],[(15,false),(13,false),(11,false),(7,false)],[(15,false),(13,false),(11,false),(31,false)],[(15,false),(13,false),(7,false),(31,false)],[(15,false),(11,false),(7,false),(31,false)],[(230,false),(236,false)],[(230,false),(247,false)],[(230,false),(268,false)]]
def block34 : Array (CNF.Clause Nat) :=
#[[(230,false),(149,false)],[(236,false),(247,false)],[(236,false),(268,false)],[(236,false),(149,false)],[(247,false),(268,false)],[(247,false),(149,false)],[(268,false),(149,false)],[(225,false),(226,false)],[(225,false),(227,false)],[(225,false),(228,false)],[(225,false),(229,false)],[(226,false),(227,false)],[(226,false),(228,false)],[(226,false),(229,false)],[(227,false),(228,false)],[(227,false),(229,false)],[(228,false),(229,false)],[(16,false),(230,true),(236,true),(247,true),(268,true),(149,true)],[(225,false),(16,true)],[(225,false),(17,true)],[(16,false),(17,false),(225,true),(230,true)],[(225,false),(230,false)],[(226,false),(16,true)],[(226,false),(18,true)],[(16,false),(18,false),(226,true),(236,true)],[(226,false),(236,false)],[(227,false),(16,true)],[(227,false),(20,true)],[(16,false),(20,false),(227,true),(247,true)],[(227,false),(247,false)],[(228,false),(16,true)],[(228,false),(24,true)],[(16,false),(24,false),(228,true),(268,true)],[(228,false),(268,false)],[(229,false),(16,true)],[(229,false),(0,true)],[(16,false),(17,false),(18,false),(20,false)],[(16,false),(17,false),(18,false),(24,false)],[(16,false),(17,false),(18,false),(0,false)],[(16,false),(17,false),(20,false),(24,false)]]
def block35 : Array (CNF.Clause Nat) :=
#[[(16,false),(17,false),(20,false),(0,false)],[(16,false),(17,false),(24,false),(0,false)],[(16,false),(18,false),(20,false),(24,false)],[(16,false),(18,false),(20,false),(0,false)],[(16,false),(18,false),(24,false),(0,false)],[(16,false),(20,false),(24,false),(0,false)],[(225,false),(241,false)],[(225,false),(252,false)],[(225,false),(273,false)],[(225,false),(154,false)],[(241,false),(252,false)],[(241,false),(273,false)],[(241,false),(154,false)],[(252,false),(273,false)],[(252,false),(154,false)],[(273,false),(154,false)],[(230,false),(231,false)],[(230,false),(232,false)],[(230,false),(233,false)],[(230,false),(234,false)],[(231,false),(232,false)],[(231,false),(233,false)],[(231,false),(234,false)],[(232,false),(233,false)],[(232,false),(234,false)],[(233,false),(234,false)],[(17,false),(225,true),(241,true),(252,true),(273,true),(154,true)],[(230,false),(17,true)],[(230,false),(16,true)],[(231,false),(17,true)],[(231,false),(19,true)],[(17,false),(19,false),(231,true),(241,true)],[(231,false),(241,false)],[(232,false),(17,true)],[(232,false),(21,true)],[(17,false),(21,false),(232,true),(252,true)],[(232,false),(252,false)],[(233,false),(17,true)],[(233,false),(25,true)],[(17,false),(25,false),(233,true),(273,true)]]
def block36 : Array (CNF.Clause Nat) :=
#[[(233,false),(273,false)],[(234,false),(17,true)],[(234,false),(1,true)],[(17,false),(16,false),(19,false),(21,false)],[(17,false),(16,false),(19,false),(25,false)],[(17,false),(16,false),(19,false),(1,false)],[(17,false),(16,false),(21,false),(25,false)],[(17,false),(16,false),(21,false),(1,false)],[(17,false),(16,false),(25,false),(1,false)],[(17,false),(19,false),(21,false),(25,false)],[(17,false),(19,false),(21,false),(1,false)],[(17,false),(19,false),(25,false),(1,false)],[(17,false),(21,false),(25,false),(1,false)],[(240,false),(226,false)],[(240,false),(257,false)],[(240,false),(278,false)],[(240,false),(159,false)],[(226,false),(257,false)],[(226,false),(278,false)],[(226,false),(159,false)],[(257,false),(278,false)],[(257,false),(159,false)],[(278,false),(159,false)],[(235,false),(236,false)],[(235,false),(237,false)],[(235,false),(238,false)],[(235,false),(239,false)],[(236,false),(237,false)],[(236,false),(238,false)],[(236,false),(239,false)],[(237,false),(238,false)],[(237,false),(239,false)],[(238,false),(239,false)],[(18,false),(240,true),(226,true),(257,true),(278,true),(159,true)],[(235,false),(18,true)],[(235,false),(19,true)],[(18,false),(19,false),(235,true),(240,true)],[(235,false),(240,false)],[(236,false),(18,true)],[(236,false),(16,true)]]
def block37 : Array (CNF.Clause Nat) :=
#[[(237,false),(18,true)],[(237,false),(22,true)],[(18,false),(22,false),(237,true),(257,true)],[(237,false),(257,false)],[(238,false),(18,true)],[(238,false),(26,true)],[(18,false),(26,false),(238,true),(278,true)],[(238,false),(278,false)],[(239,false),(18,true)],[(239,false),(2,true)],[(18,false),(19,false),(16,false),(22,false)],[(18,false),(19,false),(16,false),(26,false)],[(18,false),(19,false),(16,false),(2,false)],[(18,false),(19,false),(22,false),(26,false)],[(18,false),(19,false),(22,false),(2,false)],[(18,false),(19,false),(26,false),(2,false)],[(18,false),(16,false),(22,false),(26,false)],[(18,false),(16,false),(22,false),(2,false)],[(18,false),(16,false),(26,false),(2,false)],[(18,false),(22,false),(26,false),(2,false)],[(235,false),(231,false)],[(235,false),(262,false)],[(235,false),(283,false)],[(235,false),(164,false)],[(231,false),(262,false)],[(231,false),(283,false)],[(231,false),(164,false)],[(262,false),(283,false)],[(262,false),(164,false)],[(283,false),(164,false)],[(240,false),(241,false)],[(240,false),(242,false)],[(240,false),(243,false)],[(240,false),(244,false)],[(241,false),(242,false)],[(241,false),(243,false)],[(241,false),(244,false)],[(242,false),(243,false)],[(242,false),(244,false)],[(243,false),(244,false)]]
def block38 : Array (CNF.Clause Nat) :=
#[[(19,false),(235,true),(231,true),(262,true),(283,true),(164,true)],[(240,false),(19,true)],[(240,false),(18,true)],[(241,false),(19,true)],[(241,false),(17,true)],[(242,false),(19,true)],[(242,false),(23,true)],[(19,false),(23,false),(242,true),(262,true)],[(242,false),(262,false)],[(243,false),(19,true)],[(243,false),(27,true)],[(19,false),(27,false),(243,true),(283,true)],[(243,false),(283,false)],[(244,false),(19,true)],[(244,false),(3,true)],[(19,false),(18,false),(17,false),(23,false)],[(19,false),(18,false),(17,false),(27,false)],[(19,false),(18,false),(17,false),(3,false)],[(19,false),(18,false),(23,false),(27,false)],[(19,false),(18,false),(23,false),(3,false)],[(19,false),(18,false),(27,false),(3,false)],[(19,false),(17,false),(23,false),(27,false)],[(19,false),(17,false),(23,false),(3,false)],[(19,false),(17,false),(27,false),(3,false)],[(19,false),(23,false),(27,false),(3,false)],[(250,false),(256,false)],[(250,false),(227,false)],[(250,false),(288,false)],[(250,false),(169,false)],[(256,false),(227,false)],[(256,false),(288,false)],[(256,false),(169,false)],[(227,false),(288,false)],[(227,false),(169,false)],[(288,false),(169,false)],[(245,false),(246,false)],[(245,false),(247,false)],[(245,false),(248,false)],[(245,false),(249,false)],[(246,false),(247,false)]]
def block39 : Array (CNF.Clause Nat) :=
#[[(246,false),(248,false)],[(246,false),(249,false)],[(247,false),(248,false)],[(247,false),(249,false)],[(248,false),(249,false)],[(20,false),(250,true),(256,true),(227,true),(288,true),(169,true)],[(245,false),(20,true)],[(245,false),(21,true)],[(20,false),(21,false),(245,true),(250,true)],[(245,false),(250,false)],[(246,false),(20,true)],[(246,false),(22,true)],[(20,false),(22,false),(246,true),(256,true)],[(246,false),(256,false)],[(247,false),(20,true)],[(247,false),(16,true)],[(248,false),(20,true)],[(248,false),(28,true)],[(20,false),(28,false),(248,true),(288,true)],[(248,false),(288,false)],[(249,false),(20,true)],[(249,false),(4,true)],[(20,false),(21,false),(22,false),(16,false)],[(20,false),(21,false),(22,false),(28,false)],[(20,false),(21,false),(22,false),(4,false)],[(20,false),(21,false),(16,false),(28,false)],[(20,false),(21,false),(16,false),(4,false)],[(20,false),(21,false),(28,false),(4,false)],[(20,false),(22,false),(16,false),(28,false)],[(20,false),(22,false),(16,false),(4,false)],[(20,false),(22,false),(28,false),(4,false)],[(20,false),(16,false),(28,false),(4,false)],[(245,false),(261,false)],[(245,false),(232,false)],[(245,false),(293,false)],[(245,false),(174,false)],[(261,false),(232,false)],[(261,false),(293,false)],[(261,false),(174,false)],[(232,false),(293,false)]]
def block40 : Array (CNF.Clause Nat) :=
#[[(232,false),(174,false)],[(293,false),(174,false)],[(250,false),(251,false)],[(250,false),(252,false)],[(250,false),(253,false)],[(250,false),(254,false)],[(251,false),(252,false)],[(251,false),(253,false)],[(251,false),(254,false)],[(252,false),(253,false)],[(252,false),(254,false)],[(253,false),(254,false)],[(21,false),(245,true),(261,true),(232,true),(293,true),(174,true)],[(250,false),(21,true)],[(250,false),(20,true)],[(251,false),(21,true)],[(251,false),(23,true)],[(21,false),(23,false),(251,true),(261,true)],[(251,false),(261,false)],[(252,false),(21,true)],[(252,false),(17,true)],[(253,false),(21,true)],[(253,false),(29,true)],[(21,false),(29,false),(253,true),(293,true)],[(253,false),(293,false)],[(254,false),(21,true)],[(254,false),(5,true)],[(21,false),(20,false),(23,false),(17,false)],[(21,false),(20,false),(23,false),(29,false)],[(21,false),(20,false),(23,false),(5,false)],[(21,false),(20,false),(17,false),(29,false)],[(21,false),(20,false),(17,false),(5,false)],[(21,false),(20,false),(29,false),(5,false)],[(21,false),(23,false),(17,false),(29,false)],[(21,false),(23,false),(17,false),(5,false)],[(21,false),(23,false),(29,false),(5,false)],[(21,false),(17,false),(29,false),(5,false)],[(260,false),(246,false)],[(260,false),(237,false)],[(260,false),(298,false)]]
def block41 : Array (CNF.Clause Nat) :=
#[[(260,false),(179,false)],[(246,false),(237,false)],[(246,false),(298,false)],[(246,false),(179,false)],[(237,false),(298,false)],[(237,false),(179,false)],[(298,false),(179,false)],[(255,false),(256,false)],[(255,false),(257,false)],[(255,false),(258,false)],[(255,false),(259,false)],[(256,false),(257,false)],[(256,false),(258,false)],[(256,false),(259,false)],[(257,false),(258,false)],[(257,false),(259,false)],[(258,false),(259,false)],[(22,false),(260,true),(246,true),(237,true),(298,true),(179,true)],[(255,false),(22,true)],[(255,false),(23,true)],[(22,false),(23,false),(255,true),(260,true)],[(255,false),(260,false)],[(256,false),(22,true)],[(256,false),(20,true)],[(257,false),(22,true)],[(257,false),(18,true)],[(258,false),(22,true)],[(258,false),(30,true)],[(22,false),(30,false),(258,true),(298,true)],[(258,false),(298,false)],[(259,false),(22,true)],[(259,false),(6,true)],[(22,false),(23,false),(20,false),(18,false)],[(22,false),(23,false),(20,false),(30,false)],[(22,false),(23,false),(20,false),(6,false)],[(22,false),(23,false),(18,false),(30,false)],[(22,false),(23,false),(18,false),(6,false)],[(22,false),(23,false),(30,false),(6,false)],[(22,false),(20,false),(18,false),(30,false)],[(22,false),(20,false),(18,false),(6,false)]]
def block42 : Array (CNF.Clause Nat) :=
#[[(22,false),(20,false),(30,false),(6,false)],[(22,false),(18,false),(30,false),(6,false)],[(255,false),(251,false)],[(255,false),(242,false)],[(255,false),(303,false)],[(255,false),(184,false)],[(251,false),(242,false)],[(251,false),(303,false)],[(251,false),(184,false)],[(242,false),(303,false)],[(242,false),(184,false)],[(303,false),(184,false)],[(260,false),(261,false)],[(260,false),(262,false)],[(260,false),(263,false)],[(260,false),(264,false)],[(261,false),(262,false)],[(261,false),(263,false)],[(261,false),(264,false)],[(262,false),(263,false)],[(262,false),(264,false)],[(263,false),(264,false)],[(23,false),(255,true),(251,true),(242,true),(303,true),(184,true)],[(260,false),(23,true)],[(260,false),(22,true)],[(261,false),(23,true)],[(261,false),(21,true)],[(262,false),(23,true)],[(262,false),(19,true)],[(263,false),(23,true)],[(263,false),(31,true)],[(23,false),(31,false),(263,true),(303,true)],[(263,false),(303,false)],[(264,false),(23,true)],[(264,false),(7,true)],[(23,false),(22,false),(21,false),(19,false)],[(23,false),(22,false),(21,false),(31,false)],[(23,false),(22,false),(21,false),(7,false)],[(23,false),(22,false),(19,false),(31,false)],[(23,false),(22,false),(19,false),(7,false)]]
def block43 : Array (CNF.Clause Nat) :=
#[[(23,false),(22,false),(31,false),(7,false)],[(23,false),(21,false),(19,false),(31,false)],[(23,false),(21,false),(19,false),(7,false)],[(23,false),(21,false),(31,false),(7,false)],[(23,false),(19,false),(31,false),(7,false)],[(270,false),(276,false)],[(270,false),(287,false)],[(270,false),(228,false)],[(270,false),(189,false)],[(276,false),(287,false)],[(276,false),(228,false)],[(276,false),(189,false)],[(287,false),(228,false)],[(287,false),(189,false)],[(228,false),(189,false)],[(265,false),(266,false)],[(265,false),(267,false)],[(265,false),(268,false)],[(265,false),(269,false)],[(266,false),(267,false)],[(266,false),(268,false)],[(266,false),(269,false)],[(267,false),(268,false)],[(267,false),(269,false)],[(268,false),(269,false)],[(24,false),(270,true),(276,true),(287,true),(228,true),(189,true)],[(265,false),(24,true)],[(265,false),(25,true)],[(24,false),(25,false),(265,true),(270,true)],[(265,false),(270,false)],[(266,false),(24,true)],[(266,false),(26,true)],[(24,false),(26,false),(266,true),(276,true)],[(266,false),(276,false)],[(267,false),(24,true)],[(267,false),(28,true)],[(24,false),(28,false),(267,true),(287,true)],[(267,false),(287,false)],[(268,false),(24,true)],[(268,false),(16,true)]]
def block44 : Array (CNF.Clause Nat) :=
#[[(269,false),(24,true)],[(269,false),(8,true)],[(24,false),(25,false),(26,false),(28,false)],[(24,false),(25,false),(26,false),(16,false)],[(24,false),(25,false),(26,false),(8,false)],[(24,false),(25,false),(28,false),(16,false)],[(24,false),(25,false),(28,false),(8,false)],[(24,false),(25,false),(16,false),(8,false)],[(24,false),(26,false),(28,false),(16,false)],[(24,false),(26,false),(28,false),(8,false)],[(24,false),(26,false),(16,false),(8,false)],[(24,false),(28,false),(16,false),(8,false)],[(265,false),(281,false)],[(265,false),(292,false)],[(265,false),(233,false)],[(265,false),(194,false)],[(281,false),(292,false)],[(281,false),(233,false)],[(281,false),(194,false)],[(292,false),(233,false)],[(292,false),(194,false)],[(233,false),(194,false)],[(270,false),(271,false)],[(270,false),(272,false)],[(270,false),(273,false)],[(270,false),(274,false)],[(271,false),(272,false)],[(271,false),(273,false)],[(271,false),(274,false)],[(272,false),(273,false)],[(272,false),(274,false)],[(273,false),(274,false)],[(25,false),(265,true),(281,true),(292,true),(233,true),(194,true)],[(270,false),(25,true)],[(270,false),(24,true)],[(271,false),(25,true)],[(271,false),(27,true)],[(25,false),(27,false),(271,true),(281,true)],[(271,false),(281,false)],[(272,false),(25,true)]]
def block45 : Array (CNF.Clause Nat) :=
#[[(272,false),(29,true)],[(25,false),(29,false),(272,true),(292,true)],[(272,false),(292,false)],[(273,false),(25,true)],[(273,false),(17,true)],[(274,false),(25,true)],[(274,false),(9,true)],[(25,false),(24,false),(27,false),(29,false)],[(25,false),(24,false),(27,false),(17,false)],[(25,false),(24,false),(27,false),(9,false)],[(25,false),(24,false),(29,false),(17,false)],[(25,false),(24,false),(29,false),(9,false)],[(25,false),(24,false),(17,false),(9,false)],[(25,false),(27,false),(29,false),(17,false)],[(25,false),(27,false),(29,false),(9,false)],[(25,false),(27,false),(17,false),(9,false)],[(25,false),(29,false),(17,false),(9,false)],[(280,false),(266,false)],[(280,false),(297,false)],[(280,false),(238,false)],[(280,false),(199,false)],[(266,false),(297,false)],[(266,false),(238,false)],[(266,false),(199,false)],[(297,false),(238,false)],[(297,false),(199,false)],[(238,false),(199,false)],[(275,false),(276,false)],[(275,false),(277,false)],[(275,false),(278,false)],[(275,false),(279,false)],[(276,false),(277,false)],[(276,false),(278,false)],[(276,false),(279,false)],[(277,false),(278,false)],[(277,false),(279,false)],[(278,false),(279,false)],[(26,false),(280,true),(266,true),(297,true),(238,true),(199,true)],[(275,false),(26,true)],[(275,false),(27,true)]]
def block46 : Array (CNF.Clause Nat) :=
#[[(26,false),(27,false),(275,true),(280,true)],[(275,false),(280,false)],[(276,false),(26,true)],[(276,false),(24,true)],[(277,false),(26,true)],[(277,false),(30,true)],[(26,false),(30,false),(277,true),(297,true)],[(277,false),(297,false)],[(278,false),(26,true)],[(278,false),(18,true)],[(279,false),(26,true)],[(279,false),(10,true)],[(26,false),(27,false),(24,false),(30,false)],[(26,false),(27,false),(24,false),(18,false)],[(26,false),(27,false),(24,false),(10,false)],[(26,false),(27,false),(30,false),(18,false)],[(26,false),(27,false),(30,false),(10,false)],[(26,false),(27,false),(18,false),(10,false)],[(26,false),(24,false),(30,false),(18,false)],[(26,false),(24,false),(30,false),(10,false)],[(26,false),(24,false),(18,false),(10,false)],[(26,false),(30,false),(18,false),(10,false)],[(275,false),(271,false)],[(275,false),(302,false)],[(275,false),(243,false)],[(275,false),(204,false)],[(271,false),(302,false)],[(271,false),(243,false)],[(271,false),(204,false)],[(302,false),(243,false)],[(302,false),(204,false)],[(243,false),(204,false)],[(280,false),(281,false)],[(280,false),(282,false)],[(280,false),(283,false)],[(280,false),(284,false)],[(281,false),(282,false)],[(281,false),(283,false)],[(281,false),(284,false)],[(282,false),(283,false)]]
def block47 : Array (CNF.Clause Nat) :=
#[[(282,false),(284,false)],[(283,false),(284,false)],[(27,false),(275,true),(271,true),(302,true),(243,true),(204,true)],[(280,false),(27,true)],[(280,false),(26,true)],[(281,false),(27,true)],[(281,false),(25,true)],[(282,false),(27,true)],[(282,false),(31,true)],[(27,false),(31,false),(282,true),(302,true)],[(282,false),(302,false)],[(283,false),(27,true)],[(283,false),(19,true)],[(284,false),(27,true)],[(284,false),(11,true)],[(27,false),(26,false),(25,false),(31,false)],[(27,false),(26,false),(25,false),(19,false)],[(27,false),(26,false),(25,false),(11,false)],[(27,false),(26,false),(31,false),(19,false)],[(27,false),(26,false),(31,false),(11,false)],[(27,false),(26,false),(19,false),(11,false)],[(27,false),(25,false),(31,false),(19,false)],[(27,false),(25,false),(31,false),(11,false)],[(27,false),(25,false),(19,false),(11,false)],[(27,false),(31,false),(19,false),(11,false)],[(290,false),(296,false)],[(290,false),(267,false)],[(290,false),(248,false)],[(290,false),(209,false)],[(296,false),(267,false)],[(296,false),(248,false)],[(296,false),(209,false)],[(267,false),(248,false)],[(267,false),(209,false)],[(248,false),(209,false)],[(285,false),(286,false)],[(285,false),(287,false)],[(285,false),(288,false)],[(285,false),(289,false)],[(286,false),(287,false)]]
def block48 : Array (CNF.Clause Nat) :=
#[[(286,false),(288,false)],[(286,false),(289,false)],[(287,false),(288,false)],[(287,false),(289,false)],[(288,false),(289,false)],[(28,false),(290,true),(296,true),(267,true),(248,true),(209,true)],[(285,false),(28,true)],[(285,false),(29,true)],[(28,false),(29,false),(285,true),(290,true)],[(285,false),(290,false)],[(286,false),(28,true)],[(286,false),(30,true)],[(28,false),(30,false),(286,true),(296,true)],[(286,false),(296,false)],[(287,false),(28,true)],[(287,false),(24,true)],[(288,false),(28,true)],[(288,false),(20,true)],[(289,false),(28,true)],[(289,false),(12,true)],[(28,false),(29,false),(30,false),(24,false)],[(28,false),(29,false),(30,false),(20,false)],[(28,false),(29,false),(30,false),(12,false)],[(28,false),(29,false),(24,false),(20,false)],[(28,false),(29,false),(24,false),(12,false)],[(28,false),(29,false),(20,false),(12,false)],[(28,false),(30,false),(24,false),(20,false)],[(28,false),(30,false),(24,false),(12,false)],[(28,false),(30,false),(20,false),(12,false)],[(28,false),(24,false),(20,false),(12,false)],[(285,false),(301,false)],[(285,false),(272,false)],[(285,false),(253,false)],[(285,false),(214,false)],[(301,false),(272,false)],[(301,false),(253,false)],[(301,false),(214,false)],[(272,false),(253,false)],[(272,false),(214,false)],[(253,false),(214,false)]]
def block49 : Array (CNF.Clause Nat) :=
#[[(290,false),(291,false)],[(290,false),(292,false)],[(290,false),(293,false)],[(290,false),(294,false)],[(291,false),(292,false)],[(291,false),(293,false)],[(291,false),(294,false)],[(292,false),(293,false)],[(292,false),(294,false)],[(293,false),(294,false)],[(29,false),(285,true),(301,true),(272,true),(253,true),(214,true)],[(290,false),(29,true)],[(290,false),(28,true)],[(291,false),(29,true)],[(291,false),(31,true)],[(29,false),(31,false),(291,true),(301,true)],[(291,false),(301,false)],[(292,false),(29,true)],[(292,false),(25,true)],[(293,false),(29,true)],[(293,false),(21,true)],[(294,false),(29,true)],[(294,false),(13,true)],[(29,false),(28,false),(31,false),(25,false)],[(29,false),(28,false),(31,false),(21,false)],[(29,false),(28,false),(31,false),(13,false)],[(29,false),(28,false),(25,false),(21,false)],[(29,false),(28,false),(25,false),(13,false)],[(29,false),(28,false),(21,false),(13,false)],[(29,false),(31,false),(25,false),(21,false)],[(29,false),(31,false),(25,false),(13,false)],[(29,false),(31,false),(21,false),(13,false)],[(29,false),(25,false),(21,false),(13,false)],[(300,false),(286,false)],[(300,false),(277,false)],[(300,false),(258,false)],[(300,false),(219,false)],[(286,false),(277,false)],[(286,false),(258,false)],[(286,false),(219,false)]]
def block50 : Array (CNF.Clause Nat) :=
#[[(277,false),(258,false)],[(277,false),(219,false)],[(258,false),(219,false)],[(295,false),(296,false)],[(295,false),(297,false)],[(295,false),(298,false)],[(295,false),(299,false)],[(296,false),(297,false)],[(296,false),(298,false)],[(296,false),(299,false)],[(297,false),(298,false)],[(297,false),(299,false)],[(298,false),(299,false)],[(30,false),(300,true),(286,true),(277,true),(258,true),(219,true)],[(295,false),(30,true)],[(295,false),(31,true)],[(30,false),(31,false),(295,true),(300,true)],[(295,false),(300,false)],[(296,false),(30,true)],[(296,false),(28,true)],[(297,false),(30,true)],[(297,false),(26,true)],[(298,false),(30,true)],[(298,false),(22,true)],[(299,false),(30,true)],[(299,false),(14,true)],[(30,false),(31,false),(28,false),(26,false)],[(30,false),(31,false),(28,false),(22,false)],[(30,false),(31,false),(28,false),(14,false)],[(30,false),(31,false),(26,false),(22,false)],[(30,false),(31,false),(26,false),(14,false)],[(30,false),(31,false),(22,false),(14,false)],[(30,false),(28,false),(26,false),(22,false)],[(30,false),(28,false),(26,false),(14,false)],[(30,false),(28,false),(22,false),(14,false)],[(30,false),(26,false),(22,false),(14,false)],[(295,false),(291,false)],[(295,false),(282,false)],[(295,false),(263,false)],[(295,false),(224,false)]]
def block51 : Array (CNF.Clause Nat) :=
#[[(291,false),(282,false)],[(291,false),(263,false)],[(291,false),(224,false)],[(282,false),(263,false)],[(282,false),(224,false)],[(263,false),(224,false)],[(300,false),(301,false)],[(300,false),(302,false)],[(300,false),(303,false)],[(300,false),(304,false)],[(301,false),(302,false)],[(301,false),(303,false)],[(301,false),(304,false)],[(302,false),(303,false)],[(302,false),(304,false)],[(303,false),(304,false)],[(31,false),(295,true),(291,true),(282,true),(263,true),(224,true)],[(300,false),(31,true)],[(300,false),(30,true)],[(301,false),(31,true)],[(301,false),(29,true)],[(302,false),(31,true)],[(302,false),(27,true)],[(303,false),(31,true)],[(303,false),(23,true)],[(304,false),(31,true)],[(304,false),(15,true)],[(31,false),(30,false),(29,false),(27,false)],[(31,false),(30,false),(29,false),(23,false)],[(31,false),(30,false),(29,false),(15,false)],[(31,false),(30,false),(27,false),(23,false)],[(31,false),(30,false),(27,false),(15,false)],[(31,false),(30,false),(23,false),(15,false)],[(31,false),(29,false),(27,false),(23,false)],[(31,false),(29,false),(27,false),(15,false)],[(31,false),(29,false),(23,false),(15,false)],[(31,false),(27,false),(23,false),(15,false)],[(145,true)],[(151,true)],[(162,true)]]
def block52 : Array (CNF.Clause Nat) :=
#[[(305,false)],[(306,false)],[(307,false)],[(145,false),(305,false),(308,true)],[(145,false),(305,true),(308,false)],[(145,false),(306,false),(309,true)],[(145,false),(306,true),(309,false)],[(145,false),(307,false),(310,true)],[(145,false),(307,true),(310,false)],[(146,false),(305,false),(311,true)],[(146,false),(305,true),(311,false)],[(146,false),(306,false),(312,true)],[(146,false),(306,true),(312,false)],[(146,false),(307,false),(313,true)],[(146,false),(307,true),(313,false)],[(147,false),(305,false),(317,true)],[(147,false),(305,true),(317,false)],[(147,false),(306,false),(318,true)],[(147,false),(306,true),(318,false)],[(147,false),(307,false),(319,true)],[(147,false),(307,true),(319,false)],[(148,false),(305,false),(329,true)],[(148,false),(305,true),(329,false)],[(148,false),(306,false),(330,true)],[(148,false),(306,true),(330,false)],[(148,false),(307,false),(331,true)],[(148,false),(307,true),(331,false)],[(149,false),(305,false),(353,true)],[(149,false),(305,true),(353,false)],[(149,false),(306,false),(354,true)],[(149,false),(306,true),(354,false)],[(149,false),(307,false),(355,true)],[(149,false),(307,true),(355,false)],[(401,false),(308,true)],[(401,false),(309,true)],[(308,false),(309,false),(401,true)],[(150,false),(308,true),(305,true)],[(150,false),(308,false),(305,false)],[(150,false),(309,false),(308,false),(306,false)],[(150,false),(309,true),(308,true),(306,false)]]
def block53 : Array (CNF.Clause Nat) :=
#[[(150,false),(309,true),(308,false),(306,true)],[(150,false),(309,false),(308,true),(306,true)],[(150,false),(310,false),(401,false),(307,false)],[(150,false),(310,true),(401,true),(307,false)],[(150,false),(310,true),(401,false),(307,true)],[(150,false),(310,false),(401,true),(307,true)],[(151,false),(308,true),(314,true)],[(151,false),(308,false),(314,false)],[(151,false),(309,false),(308,false),(315,false)],[(151,false),(309,true),(308,true),(315,false)],[(151,false),(309,true),(308,false),(315,true)],[(151,false),(309,false),(308,true),(315,true)],[(151,false),(310,false),(401,false),(316,false)],[(151,false),(310,true),(401,true),(316,false)],[(151,false),(310,true),(401,false),(316,true)],[(151,false),(310,false),(401,true),(316,true)],[(152,false),(308,true),(320,true)],[(152,false),(308,false),(320,false)],[(152,false),(309,false),(308,false),(321,false)],[(152,false),(309,true),(308,true),(321,false)],[(152,false),(309,true),(308,false),(321,true)],[(152,false),(309,false),(308,true),(321,true)],[(152,false),(310,false),(401,false),(322,false)],[(152,false),(310,true),(401,true),(322,false)],[(152,false),(310,true),(401,false),(322,true)],[(152,false),(310,false),(401,true),(322,true)],[(153,false),(308,true),(332,true)],[(153,false),(308,false),(332,false)],[(153,false),(309,false),(308,false),(333,false)],[(153,false),(309,true),(308,true),(333,false)],[(153,false),(309,true),(308,false),(333,true)],[(153,false),(309,false),(308,true),(333,true)],[(153,false),(310,false),(401,false),(334,false)],[(153,false),(310,true),(401,true),(334,false)],[(153,false),(310,true),(401,false),(334,true)],[(153,false),(310,false),(401,true),(334,true)],[(154,false),(308,true),(356,true)],[(154,false),(308,false),(356,false)],[(154,false),(309,false),(308,false),(357,false)],[(154,false),(309,true),(308,true),(357,false)]]
def block54 : Array (CNF.Clause Nat) :=
#[[(154,false),(309,true),(308,false),(357,true)],[(154,false),(309,false),(308,true),(357,true)],[(154,false),(310,false),(401,false),(358,false)],[(154,false),(310,true),(401,true),(358,false)],[(154,false),(310,true),(401,false),(358,true)],[(154,false),(310,false),(401,true),(358,true)],[(402,false),(311,true)],[(402,false),(312,true)],[(311,false),(312,false),(402,true)],[(155,false),(311,true),(314,true)],[(155,false),(311,false),(314,false)],[(155,false),(312,false),(311,false),(315,false)],[(155,false),(312,true),(311,true),(315,false)],[(155,false),(312,true),(311,false),(315,true)],[(155,false),(312,false),(311,true),(315,true)],[(155,false),(313,false),(402,false),(316,false)],[(155,false),(313,true),(402,true),(316,false)],[(155,false),(313,true),(402,false),(316,true)],[(155,false),(313,false),(402,true),(316,true)],[(156,false),(311,true),(305,true)],[(156,false),(311,false),(305,false)],[(156,false),(312,false),(311,false),(306,false)],[(156,false),(312,true),(311,true),(306,false)],[(156,false),(312,true),(311,false),(306,true)],[(156,false),(312,false),(311,true),(306,true)],[(156,false),(313,false),(402,false),(307,false)],[(156,false),(313,true),(402,true),(307,false)],[(156,false),(313,true),(402,false),(307,true)],[(156,false),(313,false),(402,true),(307,true)],[(157,false),(311,true),(323,true)],[(157,false),(311,false),(323,false)],[(157,false),(312,false),(311,false),(324,false)],[(157,false),(312,true),(311,true),(324,false)],[(157,false),(312,true),(311,false),(324,true)],[(157,false),(312,false),(311,true),(324,true)],[(157,false),(313,false),(402,false),(325,false)],[(157,false),(313,true),(402,true),(325,false)],[(157,false),(313,true),(402,false),(325,true)],[(157,false),(313,false),(402,true),(325,true)],[(158,false),(311,true),(335,true)]]
def block55 : Array (CNF.Clause Nat) :=
#[[(158,false),(311,false),(335,false)],[(158,false),(312,false),(311,false),(336,false)],[(158,false),(312,true),(311,true),(336,false)],[(158,false),(312,true),(311,false),(336,true)],[(158,false),(312,false),(311,true),(336,true)],[(158,false),(313,false),(402,false),(337,false)],[(158,false),(313,true),(402,true),(337,false)],[(158,false),(313,true),(402,false),(337,true)],[(158,false),(313,false),(402,true),(337,true)],[(159,false),(311,true),(359,true)],[(159,false),(311,false),(359,false)],[(159,false),(312,false),(311,false),(360,false)],[(159,false),(312,true),(311,true),(360,false)],[(159,false),(312,true),(311,false),(360,true)],[(159,false),(312,false),(311,true),(360,true)],[(159,false),(313,false),(402,false),(361,false)],[(159,false),(313,true),(402,true),(361,false)],[(159,false),(313,true),(402,false),(361,true)],[(159,false),(313,false),(402,true),(361,true)],[(160,false),(314,false),(311,true)],[(160,false),(314,true),(311,false)],[(160,false),(315,false),(312,true)],[(160,false),(315,true),(312,false)],[(160,false),(316,false),(313,true)],[(160,false),(316,true),(313,false)],[(161,false),(314,false),(308,true)],[(161,false),(314,true),(308,false)],[(161,false),(315,false),(309,true)],[(161,false),(315,true),(309,false)],[(161,false),(316,false),(310,true)],[(161,false),(316,true),(310,false)],[(162,false),(314,false),(326,true)],[(162,false),(314,true),(326,false)],[(162,false),(315,false),(327,true)],[(162,false),(315,true),(327,false)],[(162,false),(316,false),(328,true)],[(162,false),(316,true),(328,false)],[(163,false),(314,false),(338,true)],[(163,false),(314,true),(338,false)],[(163,false),(315,false),(339,true)]]
def block56 : Array (CNF.Clause Nat) :=
#[[(163,false),(315,true),(339,false)],[(163,false),(316,false),(340,true)],[(163,false),(316,true),(340,false)],[(164,false),(314,false),(362,true)],[(164,false),(314,true),(362,false)],[(164,false),(315,false),(363,true)],[(164,false),(315,true),(363,false)],[(164,false),(316,false),(364,true)],[(164,false),(316,true),(364,false)],[(403,false),(317,true)],[(403,false),(318,true)],[(317,false),(318,false),(403,true)],[(165,false),(317,true),(320,true)],[(165,false),(317,false),(320,false)],[(165,false),(318,false),(317,false),(321,false)],[(165,false),(318,true),(317,true),(321,false)],[(165,false),(318,true),(317,false),(321,true)],[(165,false),(318,false),(317,true),(321,true)],[(165,false),(319,false),(403,false),(322,false)],[(165,false),(319,true),(403,true),(322,false)],[(165,false),(319,true),(403,false),(322,true)],[(165,false),(319,false),(403,true),(322,true)],[(166,false),(317,true),(323,true)],[(166,false),(317,false),(323,false)],[(166,false),(318,false),(317,false),(324,false)],[(166,false),(318,true),(317,true),(324,false)],[(166,false),(318,true),(317,false),(324,true)],[(166,false),(318,false),(317,true),(324,true)],[(166,false),(319,false),(403,false),(325,false)],[(166,false),(319,true),(403,true),(325,false)],[(166,false),(319,true),(403,false),(325,true)],[(166,false),(319,false),(403,true),(325,true)],[(167,false),(317,true),(305,true)],[(167,false),(317,false),(305,false)],[(167,false),(318,false),(317,false),(306,false)],[(167,false),(318,true),(317,true),(306,false)],[(167,false),(318,true),(317,false),(306,true)],[(167,false),(318,false),(317,true),(306,true)],[(167,false),(319,false),(403,false),(307,false)],[(167,false),(319,true),(403,true),(307,false)]]
def block57 : Array (CNF.Clause Nat) :=
#[[(167,false),(319,true),(403,false),(307,true)],[(167,false),(319,false),(403,true),(307,true)],[(168,false),(317,true),(341,true)],[(168,false),(317,false),(341,false)],[(168,false),(318,false),(317,false),(342,false)],[(168,false),(318,true),(317,true),(342,false)],[(168,false),(318,true),(317,false),(342,true)],[(168,false),(318,false),(317,true),(342,true)],[(168,false),(319,false),(403,false),(343,false)],[(168,false),(319,true),(403,true),(343,false)],[(168,false),(319,true),(403,false),(343,true)],[(168,false),(319,false),(403,true),(343,true)],[(169,false),(317,true),(365,true)],[(169,false),(317,false),(365,false)],[(169,false),(318,false),(317,false),(366,false)],[(169,false),(318,true),(317,true),(366,false)],[(169,false),(318,true),(317,false),(366,true)],[(169,false),(318,false),(317,true),(366,true)],[(169,false),(319,false),(403,false),(367,false)],[(169,false),(319,true),(403,true),(367,false)],[(169,false),(319,true),(403,false),(367,true)],[(169,false),(319,false),(403,true),(367,true)],[(170,false),(320,false),(317,true)],[(170,false),(320,true),(317,false)],[(170,false),(321,false),(318,true)],[(170,false),(321,true),(318,false)],[(170,false),(322,false),(319,true)],[(170,false),(322,true),(319,false)],[(171,false),(320,false),(326,true)],[(171,false),(320,true),(326,false)],[(171,false),(321,false),(327,true)],[(171,false),(321,true),(327,false)],[(171,false),(322,false),(328,true)],[(171,false),(322,true),(328,false)],[(172,false),(320,false),(308,true)],[(172,false),(320,true),(308,false)],[(172,false),(321,false),(309,true)],[(172,false),(321,true),(309,false)],[(172,false),(322,false),(310,true)],[(172,false),(322,true),(310,false)]]
def block58 : Array (CNF.Clause Nat) :=
#[[(173,false),(320,false),(344,true)],[(173,false),(320,true),(344,false)],[(173,false),(321,false),(345,true)],[(173,false),(321,true),(345,false)],[(173,false),(322,false),(346,true)],[(173,false),(322,true),(346,false)],[(174,false),(320,false),(368,true)],[(174,false),(320,true),(368,false)],[(174,false),(321,false),(369,true)],[(174,false),(321,true),(369,false)],[(174,false),(322,false),(370,true)],[(174,false),(322,true),(370,false)],[(175,false),(323,false),(326,true)],[(175,false),(323,true),(326,false)],[(175,false),(324,false),(327,true)],[(175,false),(324,true),(327,false)],[(175,false),(325,false),(328,true)],[(175,false),(325,true),(328,false)],[(176,false),(323,false),(317,true)],[(176,false),(323,true),(317,false)],[(176,false),(324,false),(318,true)],[(176,false),(324,true),(318,false)],[(176,false),(325,false),(319,true)],[(176,false),(325,true),(319,false)],[(177,false),(323,false),(311,true)],[(177,false),(323,true),(311,false)],[(177,false),(324,false),(312,true)],[(177,false),(324,true),(312,false)],[(177,false),(325,false),(313,true)],[(177,false),(325,true),(313,false)],[(178,false),(323,false),(347,true)],[(178,false),(323,true),(347,false)],[(178,false),(324,false),(348,true)],[(178,false),(324,true),(348,false)],[(178,false),(325,false),(349,true)],[(178,false),(325,true),(349,false)],[(179,false),(323,false),(371,true)],[(179,false),(323,true),(371,false)],[(179,false),(324,false),(372,true)],[(179,false),(324,true),(372,false)]]
def block59 : Array (CNF.Clause Nat) :=
#[[(179,false),(325,false),(373,true)],[(179,false),(325,true),(373,false)],[(404,false),(326,true)],[(404,false),(327,true)],[(326,false),(327,false),(404,true)],[(180,false),(326,true),(323,true)],[(180,false),(326,false),(323,false)],[(180,false),(327,false),(326,false),(324,false)],[(180,false),(327,true),(326,true),(324,false)],[(180,false),(327,true),(326,false),(324,true)],[(180,false),(327,false),(326,true),(324,true)],[(180,false),(328,false),(404,false),(325,false)],[(180,false),(328,true),(404,true),(325,false)],[(180,false),(328,true),(404,false),(325,true)],[(180,false),(328,false),(404,true),(325,true)],[(181,false),(326,true),(320,true)],[(181,false),(326,false),(320,false)],[(181,false),(327,false),(326,false),(321,false)],[(181,false),(327,true),(326,true),(321,false)],[(181,false),(327,true),(326,false),(321,true)],[(181,false),(327,false),(326,true),(321,true)],[(181,false),(328,false),(404,false),(322,false)],[(181,false),(328,true),(404,true),(322,false)],[(181,false),(328,true),(404,false),(322,true)],[(181,false),(328,false),(404,true),(322,true)],[(182,false),(326,true),(314,true)],[(182,false),(326,false),(314,false)],[(182,false),(327,false),(326,false),(315,false)],[(182,false),(327,true),(326,true),(315,false)],[(182,false),(327,true),(326,false),(315,true)],[(182,false),(327,false),(326,true),(315,true)],[(182,false),(328,false),(404,false),(316,false)],[(182,false),(328,true),(404,true),(316,false)],[(182,false),(328,true),(404,false),(316,true)],[(182,false),(328,false),(404,true),(316,true)],[(183,false),(326,true),(350,true)],[(183,false),(326,false),(350,false)],[(183,false),(327,false),(326,false),(351,false)],[(183,false),(327,true),(326,true),(351,false)],[(183,false),(327,true),(326,false),(351,true)]]
def block60 : Array (CNF.Clause Nat) :=
#[[(183,false),(327,false),(326,true),(351,true)],[(183,false),(328,false),(404,false),(352,false)],[(183,false),(328,true),(404,true),(352,false)],[(183,false),(328,true),(404,false),(352,true)],[(183,false),(328,false),(404,true),(352,true)],[(184,false),(326,true),(374,true)],[(184,false),(326,false),(374,false)],[(184,false),(327,false),(326,false),(375,false)],[(184,false),(327,true),(326,true),(375,false)],[(184,false),(327,true),(326,false),(375,true)],[(184,false),(327,false),(326,true),(375,true)],[(184,false),(328,false),(404,false),(376,false)],[(184,false),(328,true),(404,true),(376,false)],[(184,false),(328,true),(404,false),(376,true)],[(184,false),(328,false),(404,true),(376,true)],[(405,false),(329,true)],[(405,false),(330,true)],[(329,false),(330,false),(405,true)],[(185,false),(329,true),(332,true)],[(185,false),(329,false),(332,false)],[(185,false),(330,false),(329,false),(333,false)],[(185,false),(330,true),(329,true),(333,false)],[(185,false),(330,true),(329,false),(333,true)],[(185,false),(330,false),(329,true),(333,true)],[(185,false),(331,false),(405,false),(334,false)],[(185,false),(331,true),(405,true),(334,false)],[(185,false),(331,true),(405,false),(334,true)],[(185,false),(331,false),(405,true),(334,true)],[(186,false),(329,true),(335,true)],[(186,false),(329,false),(335,false)],[(186,false),(330,false),(329,false),(336,false)],[(186,false),(330,true),(329,true),(336,false)],[(186,false),(330,true),(329,false),(336,true)],[(186,false),(330,false),(329,true),(336,true)],[(186,false),(331,false),(405,false),(337,false)],[(186,false),(331,true),(405,true),(337,false)],[(186,false),(331,true),(405,false),(337,true)],[(186,false),(331,false),(405,true),(337,true)],[(187,false),(329,true),(341,true)],[(187,false),(329,false),(341,false)]]
def block61 : Array (CNF.Clause Nat) :=
#[[(187,false),(330,false),(329,false),(342,false)],[(187,false),(330,true),(329,true),(342,false)],[(187,false),(330,true),(329,false),(342,true)],[(187,false),(330,false),(329,true),(342,true)],[(187,false),(331,false),(405,false),(343,false)],[(187,false),(331,true),(405,true),(343,false)],[(187,false),(331,true),(405,false),(343,true)],[(187,false),(331,false),(405,true),(343,true)],[(188,false),(329,true),(305,true)],[(188,false),(329,false),(305,false)],[(188,false),(330,false),(329,false),(306,false)],[(188,false),(330,true),(329,true),(306,false)],[(188,false),(330,true),(329,false),(306,true)],[(188,false),(330,false),(329,true),(306,true)],[(188,false),(331,false),(405,false),(307,false)],[(188,false),(331,true),(405,true),(307,false)],[(188,false),(331,true),(405,false),(307,true)],[(188,false),(331,false),(405,true),(307,true)],[(189,false),(329,true),(377,true)],[(189,false),(329,false),(377,false)],[(189,false),(330,false),(329,false),(378,false)],[(189,false),(330,true),(329,true),(378,false)],[(189,false),(330,true),(329,false),(378,true)],[(189,false),(330,false),(329,true),(378,true)],[(189,false),(331,false),(405,false),(379,false)],[(189,false),(331,true),(405,true),(379,false)],[(189,false),(331,true),(405,false),(379,true)],[(189,false),(331,false),(405,true),(379,true)],[(190,false),(332,false),(329,true)],[(190,false),(332,true),(329,false)],[(190,false),(333,false),(330,true)],[(190,false),(333,true),(330,false)],[(190,false),(334,false),(331,true)],[(190,false),(334,true),(331,false)],[(191,false),(332,false),(338,true)],[(191,false),(332,true),(338,false)],[(191,false),(333,false),(339,true)],[(191,false),(333,true),(339,false)],[(191,false),(334,false),(340,true)],[(191,false),(334,true),(340,false)]]
def block62 : Array (CNF.Clause Nat) :=
#[[(192,false),(332,false),(344,true)],[(192,false),(332,true),(344,false)],[(192,false),(333,false),(345,true)],[(192,false),(333,true),(345,false)],[(192,false),(334,false),(346,true)],[(192,false),(334,true),(346,false)],[(193,false),(332,false),(308,true)],[(193,false),(332,true),(308,false)],[(193,false),(333,false),(309,true)],[(193,false),(333,true),(309,false)],[(193,false),(334,false),(310,true)],[(193,false),(334,true),(310,false)],[(194,false),(332,false),(380,true)],[(194,false),(332,true),(380,false)],[(194,false),(333,false),(381,true)],[(194,false),(333,true),(381,false)],[(194,false),(334,false),(382,true)],[(194,false),(334,true),(382,false)],[(195,false),(335,false),(338,true)],[(195,false),(335,true),(338,false)],[(195,false),(336,false),(339,true)],[(195,false),(336,true),(339,false)],[(195,false),(337,false),(340,true)],[(195,false),(337,true),(340,false)],[(196,false),(335,false),(329,true)],[(196,false),(335,true),(329,false)],[(196,false),(336,false),(330,true)],[(196,false),(336,true),(330,false)],[(196,false),(337,false),(331,true)],[(196,false),(337,true),(331,false)],[(197,false),(335,false),(347,true)],[(197,false),(335,true),(347,false)],[(197,false),(336,false),(348,true)],[(197,false),(336,true),(348,false)],[(197,false),(337,false),(349,true)],[(197,false),(337,true),(349,false)],[(198,false),(335,false),(311,true)],[(198,false),(335,true),(311,false)],[(198,false),(336,false),(312,true)],[(198,false),(336,true),(312,false)]]
def block63 : Array (CNF.Clause Nat) :=
#[[(198,false),(337,false),(313,true)],[(198,false),(337,true),(313,false)],[(199,false),(335,false),(383,true)],[(199,false),(335,true),(383,false)],[(199,false),(336,false),(384,true)],[(199,false),(336,true),(384,false)],[(199,false),(337,false),(385,true)],[(199,false),(337,true),(385,false)],[(406,false),(338,true)],[(406,false),(339,true)],[(338,false),(339,false),(406,true)],[(200,false),(338,true),(335,true)],[(200,false),(338,false),(335,false)],[(200,false),(339,false),(338,false),(336,false)],[(200,false),(339,true),(338,true),(336,false)],[(200,false),(339,true),(338,false),(336,true)],[(200,false),(339,false),(338,true),(336,true)],[(200,false),(340,false),(406,false),(337,false)],[(200,false),(340,true),(406,true),(337,false)],[(200,false),(340,true),(406,false),(337,true)],[(200,false),(340,false),(406,true),(337,true)],[(201,false),(338,true),(332,true)],[(201,false),(338,false),(332,false)],[(201,false),(339,false),(338,false),(333,false)],[(201,false),(339,true),(338,true),(333,false)],[(201,false),(339,true),(338,false),(333,true)],[(201,false),(339,false),(338,true),(333,true)],[(201,false),(340,false),(406,false),(334,false)],[(201,false),(340,true),(406,true),(334,false)],[(201,false),(340,true),(406,false),(334,true)],[(201,false),(340,false),(406,true),(334,true)],[(202,false),(338,true),(350,true)],[(202,false),(338,false),(350,false)],[(202,false),(339,false),(338,false),(351,false)],[(202,false),(339,true),(338,true),(351,false)],[(202,false),(339,true),(338,false),(351,true)],[(202,false),(339,false),(338,true),(351,true)],[(202,false),(340,false),(406,false),(352,false)],[(202,false),(340,true),(406,true),(352,false)],[(202,false),(340,true),(406,false),(352,true)]]
def block64 : Array (CNF.Clause Nat) :=
#[[(202,false),(340,false),(406,true),(352,true)],[(203,false),(338,true),(314,true)],[(203,false),(338,false),(314,false)],[(203,false),(339,false),(338,false),(315,false)],[(203,false),(339,true),(338,true),(315,false)],[(203,false),(339,true),(338,false),(315,true)],[(203,false),(339,false),(338,true),(315,true)],[(203,false),(340,false),(406,false),(316,false)],[(203,false),(340,true),(406,true),(316,false)],[(203,false),(340,true),(406,false),(316,true)],[(203,false),(340,false),(406,true),(316,true)],[(204,false),(338,true),(386,true)],[(204,false),(338,false),(386,false)],[(204,false),(339,false),(338,false),(387,false)],[(204,false),(339,true),(338,true),(387,false)],[(204,false),(339,true),(338,false),(387,true)],[(204,false),(339,false),(338,true),(387,true)],[(204,false),(340,false),(406,false),(388,false)],[(204,false),(340,true),(406,true),(388,false)],[(204,false),(340,true),(406,false),(388,true)],[(204,false),(340,false),(406,true),(388,true)],[(205,false),(341,false),(344,true)],[(205,false),(341,true),(344,false)],[(205,false),(342,false),(345,true)],[(205,false),(342,true),(345,false)],[(205,false),(343,false),(346,true)],[(205,false),(343,true),(346,false)],[(206,false),(341,false),(347,true)],[(206,false),(341,true),(347,false)],[(206,false),(342,false),(348,true)],[(206,false),(342,true),(348,false)],[(206,false),(343,false),(349,true)],[(206,false),(343,true),(349,false)],[(207,false),(341,false),(329,true)],[(207,false),(341,true),(329,false)],[(207,false),(342,false),(330,true)],[(207,false),(342,true),(330,false)],[(207,false),(343,false),(331,true)],[(207,false),(343,true),(331,false)],[(208,false),(341,false),(317,true)]]
def block65 : Array (CNF.Clause Nat) :=
#[[(208,false),(341,true),(317,false)],[(208,false),(342,false),(318,true)],[(208,false),(342,true),(318,false)],[(208,false),(343,false),(319,true)],[(208,false),(343,true),(319,false)],[(209,false),(341,false),(389,true)],[(209,false),(341,true),(389,false)],[(209,false),(342,false),(390,true)],[(209,false),(342,true),(390,false)],[(209,false),(343,false),(391,true)],[(209,false),(343,true),(391,false)],[(407,false),(344,true)],[(407,false),(345,true)],[(344,false),(345,false),(407,true)],[(210,false),(344,true),(341,true)],[(210,false),(344,false),(341,false)],[(210,false),(345,false),(344,false),(342,false)],[(210,false),(345,true),(344,true),(342,false)],[(210,false),(345,true),(344,false),(342,true)],[(210,false),(345,false),(344,true),(342,true)],[(210,false),(346,false),(407,false),(343,false)],[(210,false),(346,true),(407,true),(343,false)],[(210,false),(346,true),(407,false),(343,true)],[(210,false),(346,false),(407,true),(343,true)],[(211,false),(344,true),(350,true)],[(211,false),(344,false),(350,false)],[(211,false),(345,false),(344,false),(351,false)],[(211,false),(345,true),(344,true),(351,false)],[(211,false),(345,true),(344,false),(351,true)],[(211,false),(345,false),(344,true),(351,true)],[(211,false),(346,false),(407,false),(352,false)],[(211,false),(346,true),(407,true),(352,false)],[(211,false),(346,true),(407,false),(352,true)],[(211,false),(346,false),(407,true),(352,true)],[(212,false),(344,true),(332,true)],[(212,false),(344,false),(332,false)],[(212,false),(345,false),(344,false),(333,false)],[(212,false),(345,true),(344,true),(333,false)],[(212,false),(345,true),(344,false),(333,true)],[(212,false),(345,false),(344,true),(333,true)]]
def block66 : Array (CNF.Clause Nat) :=
#[[(212,false),(346,false),(407,false),(334,false)],[(212,false),(346,true),(407,true),(334,false)],[(212,false),(346,true),(407,false),(334,true)],[(212,false),(346,false),(407,true),(334,true)],[(213,false),(344,true),(320,true)],[(213,false),(344,false),(320,false)],[(213,false),(345,false),(344,false),(321,false)],[(213,false),(345,true),(344,true),(321,false)],[(213,false),(345,true),(344,false),(321,true)],[(213,false),(345,false),(344,true),(321,true)],[(213,false),(346,false),(407,false),(322,false)],[(213,false),(346,true),(407,true),(322,false)],[(213,false),(346,true),(407,false),(322,true)],[(213,false),(346,false),(407,true),(322,true)],[(214,false),(344,true),(392,true)],[(214,false),(344,false),(392,false)],[(214,false),(345,false),(344,false),(393,false)],[(214,false),(345,true),(344,true),(393,false)],[(214,false),(345,true),(344,false),(393,true)],[(214,false),(345,false),(344,true),(393,true)],[(214,false),(346,false),(407,false),(394,false)],[(214,false),(346,true),(407,true),(394,false)],[(214,false),(346,true),(407,false),(394,true)],[(214,false),(346,false),(407,true),(394,true)],[(408,false),(347,true)],[(408,false),(348,true)],[(347,false),(348,false),(408,true)],[(215,false),(347,true),(350,true)],[(215,false),(347,false),(350,false)],[(215,false),(348,false),(347,false),(351,false)],[(215,false),(348,true),(347,true),(351,false)],[(215,false),(348,true),(347,false),(351,true)],[(215,false),(348,false),(347,true),(351,true)],[(215,false),(349,false),(408,false),(352,false)],[(215,false),(349,true),(408,true),(352,false)],[(215,false),(349,true),(408,false),(352,true)],[(215,false),(349,false),(408,true),(352,true)],[(216,false),(347,true),(341,true)],[(216,false),(347,false),(341,false)],[(216,false),(348,false),(347,false),(342,false)]]
def block67 : Array (CNF.Clause Nat) :=
#[[(216,false),(348,true),(347,true),(342,false)],[(216,false),(348,true),(347,false),(342,true)],[(216,false),(348,false),(347,true),(342,true)],[(216,false),(349,false),(408,false),(343,false)],[(216,false),(349,true),(408,true),(343,false)],[(216,false),(349,true),(408,false),(343,true)],[(216,false),(349,false),(408,true),(343,true)],[(217,false),(347,true),(335,true)],[(217,false),(347,false),(335,false)],[(217,false),(348,false),(347,false),(336,false)],[(217,false),(348,true),(347,true),(336,false)],[(217,false),(348,true),(347,false),(336,true)],[(217,false),(348,false),(347,true),(336,true)],[(217,false),(349,false),(408,false),(337,false)],[(217,false),(349,true),(408,true),(337,false)],[(217,false),(349,true),(408,false),(337,true)],[(217,false),(349,false),(408,true),(337,true)],[(218,false),(347,true),(323,true)],[(218,false),(347,false),(323,false)],[(218,false),(348,false),(347,false),(324,false)],[(218,false),(348,true),(347,true),(324,false)],[(218,false),(348,true),(347,false),(324,true)],[(218,false),(348,false),(347,true),(324,true)],[(218,false),(349,false),(408,false),(325,false)],[(218,false),(349,true),(408,true),(325,false)],[(218,false),(349,true),(408,false),(325,true)],[(218,false),(349,false),(408,true),(325,true)],[(219,false),(347,true),(395,true)],[(219,false),(347,false),(395,false)],[(219,false),(348,false),(347,false),(396,false)],[(219,false),(348,true),(347,true),(396,false)],[(219,false),(348,true),(347,false),(396,true)],[(219,false),(348,false),(347,true),(396,true)],[(219,false),(349,false),(408,false),(397,false)],[(219,false),(349,true),(408,true),(397,false)],[(219,false),(349,true),(408,false),(397,true)],[(219,false),(349,false),(408,true),(397,true)],[(220,false),(350,false),(347,true)],[(220,false),(350,true),(347,false)],[(220,false),(351,false),(348,true)]]
def block68 : Array (CNF.Clause Nat) :=
#[[(220,false),(351,true),(348,false)],[(220,false),(352,false),(349,true)],[(220,false),(352,true),(349,false)],[(221,false),(350,false),(344,true)],[(221,false),(350,true),(344,false)],[(221,false),(351,false),(345,true)],[(221,false),(351,true),(345,false)],[(221,false),(352,false),(346,true)],[(221,false),(352,true),(346,false)],[(222,false),(350,false),(338,true)],[(222,false),(350,true),(338,false)],[(222,false),(351,false),(339,true)],[(222,false),(351,true),(339,false)],[(222,false),(352,false),(340,true)],[(222,false),(352,true),(340,false)],[(223,false),(350,false),(326,true)],[(223,false),(350,true),(326,false)],[(223,false),(351,false),(327,true)],[(223,false),(351,true),(327,false)],[(223,false),(352,false),(328,true)],[(223,false),(352,true),(328,false)],[(224,false),(350,false),(398,true)],[(224,false),(350,true),(398,false)],[(224,false),(351,false),(399,true)],[(224,false),(351,true),(399,false)],[(224,false),(352,false),(400,true)],[(224,false),(352,true),(400,false)],[(409,false),(353,true)],[(409,false),(354,true)],[(353,false),(354,false),(409,true)],[(225,false),(353,true),(356,true)],[(225,false),(353,false),(356,false)],[(225,false),(354,false),(353,false),(357,false)],[(225,false),(354,true),(353,true),(357,false)],[(225,false),(354,true),(353,false),(357,true)],[(225,false),(354,false),(353,true),(357,true)],[(225,false),(355,false),(409,false),(358,false)],[(225,false),(355,true),(409,true),(358,false)],[(225,false),(355,true),(409,false),(358,true)],[(225,false),(355,false),(409,true),(358,true)]]
def block69 : Array (CNF.Clause Nat) :=
#[[(226,false),(353,true),(359,true)],[(226,false),(353,false),(359,false)],[(226,false),(354,false),(353,false),(360,false)],[(226,false),(354,true),(353,true),(360,false)],[(226,false),(354,true),(353,false),(360,true)],[(226,false),(354,false),(353,true),(360,true)],[(226,false),(355,false),(409,false),(361,false)],[(226,false),(355,true),(409,true),(361,false)],[(226,false),(355,true),(409,false),(361,true)],[(226,false),(355,false),(409,true),(361,true)],[(227,false),(353,true),(365,true)],[(227,false),(353,false),(365,false)],[(227,false),(354,false),(353,false),(366,false)],[(227,false),(354,true),(353,true),(366,false)],[(227,false),(354,true),(353,false),(366,true)],[(227,false),(354,false),(353,true),(366,true)],[(227,false),(355,false),(409,false),(367,false)],[(227,false),(355,true),(409,true),(367,false)],[(227,false),(355,true),(409,false),(367,true)],[(227,false),(355,false),(409,true),(367,true)],[(228,false),(353,true),(377,true)],[(228,false),(353,false),(377,false)],[(228,false),(354,false),(353,false),(378,false)],[(228,false),(354,true),(353,true),(378,false)],[(228,false),(354,true),(353,false),(378,true)],[(228,false),(354,false),(353,true),(378,true)],[(228,false),(355,false),(409,false),(379,false)],[(228,false),(355,true),(409,true),(379,false)],[(228,false),(355,true),(409,false),(379,true)],[(228,false),(355,false),(409,true),(379,true)],[(229,false),(353,true),(305,true)],[(229,false),(353,false),(305,false)],[(229,false),(354,false),(353,false),(306,false)],[(229,false),(354,true),(353,true),(306,false)],[(229,false),(354,true),(353,false),(306,true)],[(229,false),(354,false),(353,true),(306,true)],[(229,false),(355,false),(409,false),(307,false)],[(229,false),(355,true),(409,true),(307,false)],[(229,false),(355,true),(409,false),(307,true)],[(229,false),(355,false),(409,true),(307,true)]]
def block70 : Array (CNF.Clause Nat) :=
#[[(230,false),(356,false),(353,true)],[(230,false),(356,true),(353,false)],[(230,false),(357,false),(354,true)],[(230,false),(357,true),(354,false)],[(230,false),(358,false),(355,true)],[(230,false),(358,true),(355,false)],[(231,false),(356,false),(362,true)],[(231,false),(356,true),(362,false)],[(231,false),(357,false),(363,true)],[(231,false),(357,true),(363,false)],[(231,false),(358,false),(364,true)],[(231,false),(358,true),(364,false)],[(232,false),(356,false),(368,true)],[(232,false),(356,true),(368,false)],[(232,false),(357,false),(369,true)],[(232,false),(357,true),(369,false)],[(232,false),(358,false),(370,true)],[(232,false),(358,true),(370,false)],[(233,false),(356,false),(380,true)],[(233,false),(356,true),(380,false)],[(233,false),(357,false),(381,true)],[(233,false),(357,true),(381,false)],[(233,false),(358,false),(382,true)],[(233,false),(358,true),(382,false)],[(234,false),(356,false),(308,true)],[(234,false),(356,true),(308,false)],[(234,false),(357,false),(309,true)],[(234,false),(357,true),(309,false)],[(234,false),(358,false),(310,true)],[(234,false),(358,true),(310,false)],[(235,false),(359,false),(362,true)],[(235,false),(359,true),(362,false)],[(235,false),(360,false),(363,true)],[(235,false),(360,true),(363,false)],[(235,false),(361,false),(364,true)],[(235,false),(361,true),(364,false)],[(236,false),(359,false),(353,true)],[(236,false),(359,true),(353,false)],[(236,false),(360,false),(354,true)],[(236,false),(360,true),(354,false)]]
def block71 : Array (CNF.Clause Nat) :=
#[[(236,false),(361,false),(355,true)],[(236,false),(361,true),(355,false)],[(237,false),(359,false),(371,true)],[(237,false),(359,true),(371,false)],[(237,false),(360,false),(372,true)],[(237,false),(360,true),(372,false)],[(237,false),(361,false),(373,true)],[(237,false),(361,true),(373,false)],[(238,false),(359,false),(383,true)],[(238,false),(359,true),(383,false)],[(238,false),(360,false),(384,true)],[(238,false),(360,true),(384,false)],[(238,false),(361,false),(385,true)],[(238,false),(361,true),(385,false)],[(239,false),(359,false),(311,true)],[(239,false),(359,true),(311,false)],[(239,false),(360,false),(312,true)],[(239,false),(360,true),(312,false)],[(239,false),(361,false),(313,true)],[(239,false),(361,true),(313,false)],[(410,false),(362,true)],[(410,false),(363,true)],[(362,false),(363,false),(410,true)],[(240,false),(362,true),(359,true)],[(240,false),(362,false),(359,false)],[(240,false),(363,false),(362,false),(360,false)],[(240,false),(363,true),(362,true),(360,false)],[(240,false),(363,true),(362,false),(360,true)],[(240,false),(363,false),(362,true),(360,true)],[(240,false),(364,false),(410,false),(361,false)],[(240,false),(364,true),(410,true),(361,false)],[(240,false),(364,true),(410,false),(361,true)],[(240,false),(364,false),(410,true),(361,true)],[(241,false),(362,true),(356,true)],[(241,false),(362,false),(356,false)],[(241,false),(363,false),(362,false),(357,false)],[(241,false),(363,true),(362,true),(357,false)],[(241,false),(363,true),(362,false),(357,true)],[(241,false),(363,false),(362,true),(357,true)],[(241,false),(364,false),(410,false),(358,false)]]
def block72 : Array (CNF.Clause Nat) :=
#[[(241,false),(364,true),(410,true),(358,false)],[(241,false),(364,true),(410,false),(358,true)],[(241,false),(364,false),(410,true),(358,true)],[(242,false),(362,true),(374,true)],[(242,false),(362,false),(374,false)],[(242,false),(363,false),(362,false),(375,false)],[(242,false),(363,true),(362,true),(375,false)],[(242,false),(363,true),(362,false),(375,true)],[(242,false),(363,false),(362,true),(375,true)],[(242,false),(364,false),(410,false),(376,false)],[(242,false),(364,true),(410,true),(376,false)],[(242,false),(364,true),(410,false),(376,true)],[(242,false),(364,false),(410,true),(376,true)],[(243,false),(362,true),(386,true)],[(243,false),(362,false),(386,false)],[(243,false),(363,false),(362,false),(387,false)],[(243,false),(363,true),(362,true),(387,false)],[(243,false),(363,true),(362,false),(387,true)],[(243,false),(363,false),(362,true),(387,true)],[(243,false),(364,false),(410,false),(388,false)],[(243,false),(364,true),(410,true),(388,false)],[(243,false),(364,true),(410,false),(388,true)],[(243,false),(364,false),(410,true),(388,true)],[(244,false),(362,true),(314,true)],[(244,false),(362,false),(314,false)],[(244,false),(363,false),(362,false),(315,false)],[(244,false),(363,true),(362,true),(315,false)],[(244,false),(363,true),(362,false),(315,true)],[(244,false),(363,false),(362,true),(315,true)],[(244,false),(364,false),(410,false),(316,false)],[(244,false),(364,true),(410,true),(316,false)],[(244,false),(364,true),(410,false),(316,true)],[(244,false),(364,false),(410,true),(316,true)],[(245,false),(365,false),(368,true)],[(245,false),(365,true),(368,false)],[(245,false),(366,false),(369,true)],[(245,false),(366,true),(369,false)],[(245,false),(367,false),(370,true)],[(245,false),(367,true),(370,false)],[(246,false),(365,false),(371,true)]]
def block73 : Array (CNF.Clause Nat) :=
#[[(246,false),(365,true),(371,false)],[(246,false),(366,false),(372,true)],[(246,false),(366,true),(372,false)],[(246,false),(367,false),(373,true)],[(246,false),(367,true),(373,false)],[(247,false),(365,false),(353,true)],[(247,false),(365,true),(353,false)],[(247,false),(366,false),(354,true)],[(247,false),(366,true),(354,false)],[(247,false),(367,false),(355,true)],[(247,false),(367,true),(355,false)],[(248,false),(365,false),(389,true)],[(248,false),(365,true),(389,false)],[(248,false),(366,false),(390,true)],[(248,false),(366,true),(390,false)],[(248,false),(367,false),(391,true)],[(248,false),(367,true),(391,false)],[(249,false),(365,false),(317,true)],[(249,false),(365,true),(317,false)],[(249,false),(366,false),(318,true)],[(249,false),(366,true),(318,false)],[(249,false),(367,false),(319,true)],[(249,false),(367,true),(319,false)],[(411,false),(368,true)],[(411,false),(369,true)],[(368,false),(369,false),(411,true)],[(250,false),(368,true),(365,true)],[(250,false),(368,false),(365,false)],[(250,false),(369,false),(368,false),(366,false)],[(250,false),(369,true),(368,true),(366,false)],[(250,false),(369,true),(368,false),(366,true)],[(250,false),(369,false),(368,true),(366,true)],[(250,false),(370,false),(411,false),(367,false)],[(250,false),(370,true),(411,true),(367,false)],[(250,false),(370,true),(411,false),(367,true)],[(250,false),(370,false),(411,true),(367,true)],[(251,false),(368,true),(374,true)],[(251,false),(368,false),(374,false)],[(251,false),(369,false),(368,false),(375,false)],[(251,false),(369,true),(368,true),(375,false)]]
def block74 : Array (CNF.Clause Nat) :=
#[[(251,false),(369,true),(368,false),(375,true)],[(251,false),(369,false),(368,true),(375,true)],[(251,false),(370,false),(411,false),(376,false)],[(251,false),(370,true),(411,true),(376,false)],[(251,false),(370,true),(411,false),(376,true)],[(251,false),(370,false),(411,true),(376,true)],[(252,false),(368,true),(356,true)],[(252,false),(368,false),(356,false)],[(252,false),(369,false),(368,false),(357,false)],[(252,false),(369,true),(368,true),(357,false)],[(252,false),(369,true),(368,false),(357,true)],[(252,false),(369,false),(368,true),(357,true)],[(252,false),(370,false),(411,false),(358,false)],[(252,false),(370,true),(411,true),(358,false)],[(252,false),(370,true),(411,false),(358,true)],[(252,false),(370,false),(411,true),(358,true)],[(253,false),(368,true),(392,true)],[(253,false),(368,false),(392,false)],[(253,false),(369,false),(368,false),(393,false)],[(253,false),(369,true),(368,true),(393,false)],[(253,false),(369,true),(368,false),(393,true)],[(253,false),(369,false),(368,true),(393,true)],[(253,false),(370,false),(411,false),(394,false)],[(253,false),(370,true),(411,true),(394,false)],[(253,false),(370,true),(411,false),(394,true)],[(253,false),(370,false),(411,true),(394,true)],[(254,false),(368,true),(320,true)],[(254,false),(368,false),(320,false)],[(254,false),(369,false),(368,false),(321,false)],[(254,false),(369,true),(368,true),(321,false)],[(254,false),(369,true),(368,false),(321,true)],[(254,false),(369,false),(368,true),(321,true)],[(254,false),(370,false),(411,false),(322,false)],[(254,false),(370,true),(411,true),(322,false)],[(254,false),(370,true),(411,false),(322,true)],[(254,false),(370,false),(411,true),(322,true)],[(412,false),(371,true)],[(412,false),(372,true)],[(371,false),(372,false),(412,true)],[(255,false),(371,true),(374,true)]]
def block75 : Array (CNF.Clause Nat) :=
#[[(255,false),(371,false),(374,false)],[(255,false),(372,false),(371,false),(375,false)],[(255,false),(372,true),(371,true),(375,false)],[(255,false),(372,true),(371,false),(375,true)],[(255,false),(372,false),(371,true),(375,true)],[(255,false),(373,false),(412,false),(376,false)],[(255,false),(373,true),(412,true),(376,false)],[(255,false),(373,true),(412,false),(376,true)],[(255,false),(373,false),(412,true),(376,true)],[(256,false),(371,true),(365,true)],[(256,false),(371,false),(365,false)],[(256,false),(372,false),(371,false),(366,false)],[(256,false),(372,true),(371,true),(366,false)],[(256,false),(372,true),(371,false),(366,true)],[(256,false),(372,false),(371,true),(366,true)],[(256,false),(373,false),(412,false),(367,false)],[(256,false),(373,true),(412,true),(367,false)],[(256,false),(373,true),(412,false),(367,true)],[(256,false),(373,false),(412,true),(367,true)],[(257,false),(371,true),(359,true)],[(257,false),(371,false),(359,false)],[(257,false),(372,false),(371,false),(360,false)],[(257,false),(372,true),(371,true),(360,false)],[(257,false),(372,true),(371,false),(360,true)],[(257,false),(372,false),(371,true),(360,true)],[(257,false),(373,false),(412,false),(361,false)],[(257,false),(373,true),(412,true),(361,false)],[(257,false),(373,true),(412,false),(361,true)],[(257,false),(373,false),(412,true),(361,true)],[(258,false),(371,true),(395,true)],[(258,false),(371,false),(395,false)],[(258,false),(372,false),(371,false),(396,false)],[(258,false),(372,true),(371,true),(396,false)],[(258,false),(372,true),(371,false),(396,true)],[(258,false),(372,false),(371,true),(396,true)],[(258,false),(373,false),(412,false),(397,false)],[(258,false),(373,true),(412,true),(397,false)],[(258,false),(373,true),(412,false),(397,true)],[(258,false),(373,false),(412,true),(397,true)],[(259,false),(371,true),(323,true)]]
def block76 : Array (CNF.Clause Nat) :=
#[[(259,false),(371,false),(323,false)],[(259,false),(372,false),(371,false),(324,false)],[(259,false),(372,true),(371,true),(324,false)],[(259,false),(372,true),(371,false),(324,true)],[(259,false),(372,false),(371,true),(324,true)],[(259,false),(373,false),(412,false),(325,false)],[(259,false),(373,true),(412,true),(325,false)],[(259,false),(373,true),(412,false),(325,true)],[(259,false),(373,false),(412,true),(325,true)],[(260,false),(374,false),(371,true)],[(260,false),(374,true),(371,false)],[(260,false),(375,false),(372,true)],[(260,false),(375,true),(372,false)],[(260,false),(376,false),(373,true)],[(260,false),(376,true),(373,false)],[(261,false),(374,false),(368,true)],[(261,false),(374,true),(368,false)],[(261,false),(375,false),(369,true)],[(261,false),(375,true),(369,false)],[(261,false),(376,false),(370,true)],[(261,false),(376,true),(370,false)],[(262,false),(374,false),(362,true)],[(262,false),(374,true),(362,false)],[(262,false),(375,false),(363,true)],[(262,false),(375,true),(363,false)],[(262,false),(376,false),(364,true)],[(262,false),(376,true),(364,false)],[(263,false),(374,false),(398,true)],[(263,false),(374,true),(398,false)],[(263,false),(375,false),(399,true)],[(263,false),(375,true),(399,false)],[(263,false),(376,false),(400,true)],[(263,false),(376,true),(400,false)],[(264,false),(374,false),(326,true)],[(264,false),(374,true),(326,false)],[(264,false),(375,false),(327,true)],[(264,false),(375,true),(327,false)],[(264,false),(376,false),(328,true)],[(264,false),(376,true),(328,false)],[(265,false),(377,false),(380,true)]]
def block77 : Array (CNF.Clause Nat) :=
#[[(265,false),(377,true),(380,false)],[(265,false),(378,false),(381,true)],[(265,false),(378,true),(381,false)],[(265,false),(379,false),(382,true)],[(265,false),(379,true),(382,false)],[(266,false),(377,false),(383,true)],[(266,false),(377,true),(383,false)],[(266,false),(378,false),(384,true)],[(266,false),(378,true),(384,false)],[(266,false),(379,false),(385,true)],[(266,false),(379,true),(385,false)],[(267,false),(377,false),(389,true)],[(267,false),(377,true),(389,false)],[(267,false),(378,false),(390,true)],[(267,false),(378,true),(390,false)],[(267,false),(379,false),(391,true)],[(267,false),(379,true),(391,false)],[(268,false),(377,false),(353,true)],[(268,false),(377,true),(353,false)],[(268,false),(378,false),(354,true)],[(268,false),(378,true),(354,false)],[(268,false),(379,false),(355,true)],[(268,false),(379,true),(355,false)],[(269,false),(377,false),(329,true)],[(269,false),(377,true),(329,false)],[(269,false),(378,false),(330,true)],[(269,false),(378,true),(330,false)],[(269,false),(379,false),(331,true)],[(269,false),(379,true),(331,false)],[(413,false),(380,true)],[(413,false),(381,true)],[(380,false),(381,false),(413,true)],[(270,false),(380,true),(377,true)],[(270,false),(380,false),(377,false)],[(270,false),(381,false),(380,false),(378,false)],[(270,false),(381,true),(380,true),(378,false)],[(270,false),(381,true),(380,false),(378,true)],[(270,false),(381,false),(380,true),(378,true)],[(270,false),(382,false),(413,false),(379,false)],[(270,false),(382,true),(413,true),(379,false)]]
def block78 : Array (CNF.Clause Nat) :=
#[[(270,false),(382,true),(413,false),(379,true)],[(270,false),(382,false),(413,true),(379,true)],[(271,false),(380,true),(386,true)],[(271,false),(380,false),(386,false)],[(271,false),(381,false),(380,false),(387,false)],[(271,false),(381,true),(380,true),(387,false)],[(271,false),(381,true),(380,false),(387,true)],[(271,false),(381,false),(380,true),(387,true)],[(271,false),(382,false),(413,false),(388,false)],[(271,false),(382,true),(413,true),(388,false)],[(271,false),(382,true),(413,false),(388,true)],[(271,false),(382,false),(413,true),(388,true)],[(272,false),(380,true),(392,true)],[(272,false),(380,false),(392,false)],[(272,false),(381,false),(380,false),(393,false)],[(272,false),(381,true),(380,true),(393,false)],[(272,false),(381,true),(380,false),(393,true)],[(272,false),(381,false),(380,true),(393,true)],[(272,false),(382,false),(413,false),(394,false)],[(272,false),(382,true),(413,true),(394,false)],[(272,false),(382,true),(413,false),(394,true)],[(272,false),(382,false),(413,true),(394,true)],[(273,false),(380,true),(356,true)],[(273,false),(380,false),(356,false)],[(273,false),(381,false),(380,false),(357,false)],[(273,false),(381,true),(380,true),(357,false)],[(273,false),(381,true),(380,false),(357,true)],[(273,false),(381,false),(380,true),(357,true)],[(273,false),(382,false),(413,false),(358,false)],[(273,false),(382,true),(413,true),(358,false)],[(273,false),(382,true),(413,false),(358,true)],[(273,false),(382,false),(413,true),(358,true)],[(274,false),(380,true),(332,true)],[(274,false),(380,false),(332,false)],[(274,false),(381,false),(380,false),(333,false)],[(274,false),(381,true),(380,true),(333,false)],[(274,false),(381,true),(380,false),(333,true)],[(274,false),(381,false),(380,true),(333,true)],[(274,false),(382,false),(413,false),(334,false)],[(274,false),(382,true),(413,true),(334,false)]]
def block79 : Array (CNF.Clause Nat) :=
#[[(274,false),(382,true),(413,false),(334,true)],[(274,false),(382,false),(413,true),(334,true)],[(414,false),(383,true)],[(414,false),(384,true)],[(383,false),(384,false),(414,true)],[(275,false),(383,true),(386,true)],[(275,false),(383,false),(386,false)],[(275,false),(384,false),(383,false),(387,false)],[(275,false),(384,true),(383,true),(387,false)],[(275,false),(384,true),(383,false),(387,true)],[(275,false),(384,false),(383,true),(387,true)],[(275,false),(385,false),(414,false),(388,false)],[(275,false),(385,true),(414,true),(388,false)],[(275,false),(385,true),(414,false),(388,true)],[(275,false),(385,false),(414,true),(388,true)],[(276,false),(383,true),(377,true)],[(276,false),(383,false),(377,false)],[(276,false),(384,false),(383,false),(378,false)],[(276,false),(384,true),(383,true),(378,false)],[(276,false),(384,true),(383,false),(378,true)],[(276,false),(384,false),(383,true),(378,true)],[(276,false),(385,false),(414,false),(379,false)],[(276,false),(385,true),(414,true),(379,false)],[(276,false),(385,true),(414,false),(379,true)],[(276,false),(385,false),(414,true),(379,true)],[(277,false),(383,true),(395,true)],[(277,false),(383,false),(395,false)],[(277,false),(384,false),(383,false),(396,false)],[(277,false),(384,true),(383,true),(396,false)],[(277,false),(384,true),(383,false),(396,true)],[(277,false),(384,false),(383,true),(396,true)],[(277,false),(385,false),(414,false),(397,false)],[(277,false),(385,true),(414,true),(397,false)],[(277,false),(385,true),(414,false),(397,true)],[(277,false),(385,false),(414,true),(397,true)],[(278,false),(383,true),(359,true)],[(278,false),(383,false),(359,false)],[(278,false),(384,false),(383,false),(360,false)],[(278,false),(384,true),(383,true),(360,false)],[(278,false),(384,true),(383,false),(360,true)]]
def block80 : Array (CNF.Clause Nat) :=
#[[(278,false),(384,false),(383,true),(360,true)],[(278,false),(385,false),(414,false),(361,false)],[(278,false),(385,true),(414,true),(361,false)],[(278,false),(385,true),(414,false),(361,true)],[(278,false),(385,false),(414,true),(361,true)],[(279,false),(383,true),(335,true)],[(279,false),(383,false),(335,false)],[(279,false),(384,false),(383,false),(336,false)],[(279,false),(384,true),(383,true),(336,false)],[(279,false),(384,true),(383,false),(336,true)],[(279,false),(384,false),(383,true),(336,true)],[(279,false),(385,false),(414,false),(337,false)],[(279,false),(385,true),(414,true),(337,false)],[(279,false),(385,true),(414,false),(337,true)],[(279,false),(385,false),(414,true),(337,true)],[(280,false),(386,false),(383,true)],[(280,false),(386,true),(383,false)],[(280,false),(387,false),(384,true)],[(280,false),(387,true),(384,false)],[(280,false),(388,false),(385,true)],[(280,false),(388,true),(385,false)],[(281,false),(386,false),(380,true)],[(281,false),(386,true),(380,false)],[(281,false),(387,false),(381,true)],[(281,false),(387,true),(381,false)],[(281,false),(388,false),(382,true)],[(281,false),(388,true),(382,false)],[(282,false),(386,false),(398,true)],[(282,false),(386,true),(398,false)],[(282,false),(387,false),(399,true)],[(282,false),(387,true),(399,false)],[(282,false),(388,false),(400,true)],[(282,false),(388,true),(400,false)],[(283,false),(386,false),(362,true)],[(283,false),(386,true),(362,false)],[(283,false),(387,false),(363,true)],[(283,false),(387,true),(363,false)],[(283,false),(388,false),(364,true)],[(283,false),(388,true),(364,false)],[(284,false),(386,false),(338,true)]]
def block81 : Array (CNF.Clause Nat) :=
#[[(284,false),(386,true),(338,false)],[(284,false),(387,false),(339,true)],[(284,false),(387,true),(339,false)],[(284,false),(388,false),(340,true)],[(284,false),(388,true),(340,false)],[(415,false),(389,true)],[(415,false),(390,true)],[(389,false),(390,false),(415,true)],[(285,false),(389,true),(392,true)],[(285,false),(389,false),(392,false)],[(285,false),(390,false),(389,false),(393,false)],[(285,false),(390,true),(389,true),(393,false)],[(285,false),(390,true),(389,false),(393,true)],[(285,false),(390,false),(389,true),(393,true)],[(285,false),(391,false),(415,false),(394,false)],[(285,false),(391,true),(415,true),(394,false)],[(285,false),(391,true),(415,false),(394,true)],[(285,false),(391,false),(415,true),(394,true)],[(286,false),(389,true),(395,true)],[(286,false),(389,false),(395,false)],[(286,false),(390,false),(389,false),(396,false)],[(286,false),(390,true),(389,true),(396,false)],[(286,false),(390,true),(389,false),(396,true)],[(286,false),(390,false),(389,true),(396,true)],[(286,false),(391,false),(415,false),(397,false)],[(286,false),(391,true),(415,true),(397,false)],[(286,false),(391,true),(415,false),(397,true)],[(286,false),(391,false),(415,true),(397,true)],[(287,false),(389,true),(377,true)],[(287,false),(389,false),(377,false)],[(287,false),(390,false),(389,false),(378,false)],[(287,false),(390,true),(389,true),(378,false)],[(287,false),(390,true),(389,false),(378,true)],[(287,false),(390,false),(389,true),(378,true)],[(287,false),(391,false),(415,false),(379,false)],[(287,false),(391,true),(415,true),(379,false)],[(287,false),(391,true),(415,false),(379,true)],[(287,false),(391,false),(415,true),(379,true)],[(288,false),(389,true),(365,true)],[(288,false),(389,false),(365,false)]]
def block82 : Array (CNF.Clause Nat) :=
#[[(288,false),(390,false),(389,false),(366,false)],[(288,false),(390,true),(389,true),(366,false)],[(288,false),(390,true),(389,false),(366,true)],[(288,false),(390,false),(389,true),(366,true)],[(288,false),(391,false),(415,false),(367,false)],[(288,false),(391,true),(415,true),(367,false)],[(288,false),(391,true),(415,false),(367,true)],[(288,false),(391,false),(415,true),(367,true)],[(289,false),(389,true),(341,true)],[(289,false),(389,false),(341,false)],[(289,false),(390,false),(389,false),(342,false)],[(289,false),(390,true),(389,true),(342,false)],[(289,false),(390,true),(389,false),(342,true)],[(289,false),(390,false),(389,true),(342,true)],[(289,false),(391,false),(415,false),(343,false)],[(289,false),(391,true),(415,true),(343,false)],[(289,false),(391,true),(415,false),(343,true)],[(289,false),(391,false),(415,true),(343,true)],[(290,false),(392,false),(389,true)],[(290,false),(392,true),(389,false)],[(290,false),(393,false),(390,true)],[(290,false),(393,true),(390,false)],[(290,false),(394,false),(391,true)],[(290,false),(394,true),(391,false)],[(291,false),(392,false),(398,true)],[(291,false),(392,true),(398,false)],[(291,false),(393,false),(399,true)],[(291,false),(393,true),(399,false)],[(291,false),(394,false),(400,true)],[(291,false),(394,true),(400,false)],[(292,false),(392,false),(380,true)],[(292,false),(392,true),(380,false)],[(292,false),(393,false),(381,true)],[(292,false),(393,true),(381,false)],[(292,false),(394,false),(382,true)],[(292,false),(394,true),(382,false)],[(293,false),(392,false),(368,true)],[(293,false),(392,true),(368,false)],[(293,false),(393,false),(369,true)],[(293,false),(393,true),(369,false)]]
def block83 : Array (CNF.Clause Nat) :=
#[[(293,false),(394,false),(370,true)],[(293,false),(394,true),(370,false)],[(294,false),(392,false),(344,true)],[(294,false),(392,true),(344,false)],[(294,false),(393,false),(345,true)],[(294,false),(393,true),(345,false)],[(294,false),(394,false),(346,true)],[(294,false),(394,true),(346,false)],[(295,false),(395,false),(398,true)],[(295,false),(395,true),(398,false)],[(295,false),(396,false),(399,true)],[(295,false),(396,true),(399,false)],[(295,false),(397,false),(400,true)],[(295,false),(397,true),(400,false)],[(296,false),(395,false),(389,true)],[(296,false),(395,true),(389,false)],[(296,false),(396,false),(390,true)],[(296,false),(396,true),(390,false)],[(296,false),(397,false),(391,true)],[(296,false),(397,true),(391,false)],[(297,false),(395,false),(383,true)],[(297,false),(395,true),(383,false)],[(297,false),(396,false),(384,true)],[(297,false),(396,true),(384,false)],[(297,false),(397,false),(385,true)],[(297,false),(397,true),(385,false)],[(298,false),(395,false),(371,true)],[(298,false),(395,true),(371,false)],[(298,false),(396,false),(372,true)],[(298,false),(396,true),(372,false)],[(298,false),(397,false),(373,true)],[(298,false),(397,true),(373,false)],[(299,false),(395,false),(347,true)],[(299,false),(395,true),(347,false)],[(299,false),(396,false),(348,true)],[(299,false),(396,true),(348,false)],[(299,false),(397,false),(349,true)],[(299,false),(397,true),(349,false)],[(416,false),(398,true)],[(416,false),(399,true)]]
def block84 : Array (CNF.Clause Nat) :=
#[[(398,false),(399,false),(416,true)],[(300,false),(398,true),(395,true)],[(300,false),(398,false),(395,false)],[(300,false),(399,false),(398,false),(396,false)],[(300,false),(399,true),(398,true),(396,false)],[(300,false),(399,true),(398,false),(396,true)],[(300,false),(399,false),(398,true),(396,true)],[(300,false),(400,false),(416,false),(397,false)],[(300,false),(400,true),(416,true),(397,false)],[(300,false),(400,true),(416,false),(397,true)],[(300,false),(400,false),(416,true),(397,true)],[(301,false),(398,true),(392,true)],[(301,false),(398,false),(392,false)],[(301,false),(399,false),(398,false),(393,false)],[(301,false),(399,true),(398,true),(393,false)],[(301,false),(399,true),(398,false),(393,true)],[(301,false),(399,false),(398,true),(393,true)],[(301,false),(400,false),(416,false),(394,false)],[(301,false),(400,true),(416,true),(394,false)],[(301,false),(400,true),(416,false),(394,true)],[(301,false),(400,false),(416,true),(394,true)],[(302,false),(398,true),(386,true)],[(302,false),(398,false),(386,false)],[(302,false),(399,false),(398,false),(387,false)],[(302,false),(399,true),(398,true),(387,false)],[(302,false),(399,true),(398,false),(387,true)],[(302,false),(399,false),(398,true),(387,true)],[(302,false),(400,false),(416,false),(388,false)],[(302,false),(400,true),(416,true),(388,false)],[(302,false),(400,true),(416,false),(388,true)],[(302,false),(400,false),(416,true),(388,true)],[(303,false),(398,true),(374,true)],[(303,false),(398,false),(374,false)],[(303,false),(399,false),(398,false),(375,false)],[(303,false),(399,true),(398,true),(375,false)],[(303,false),(399,true),(398,false),(375,true)],[(303,false),(399,false),(398,true),(375,true)],[(303,false),(400,false),(416,false),(376,false)],[(303,false),(400,true),(416,true),(376,false)],[(303,false),(400,true),(416,false),(376,true)]]
def block85 : Array (CNF.Clause Nat) :=
#[[(303,false),(400,false),(416,true),(376,true)],[(304,false),(398,true),(350,true)],[(304,false),(398,false),(350,false)],[(304,false),(399,false),(398,false),(351,false)],[(304,false),(399,true),(398,true),(351,false)],[(304,false),(399,true),(398,false),(351,true)],[(304,false),(399,false),(398,true),(351,true)],[(304,false),(400,false),(416,false),(352,false)],[(304,false),(400,true),(416,true),(352,false)],[(304,false),(400,true),(416,false),(352,true)],[(304,false),(400,false),(416,true),(352,true)],[(0,false),(1,false),(2,false),(3,false)],[(4,false),(5,false),(6,false),(7,false)],[(8,false),(9,false),(10,false),(11,false)],[(12,false),(13,false),(14,false),(15,false)],[(16,false),(17,false),(18,false),(19,false)],[(20,false),(21,false),(22,false),(23,false)],[(24,false),(25,false),(26,false),(27,false)],[(28,false),(29,false),(30,false),(31,false)],[(0,false),(1,false),(4,false),(5,false)],[(2,false),(3,false),(6,false),(7,false)],[(8,false),(9,false),(12,false),(13,false)],[(10,false),(11,false),(14,false),(15,false)],[(16,false),(17,false),(20,false),(21,false)],[(18,false),(19,false),(22,false),(23,false)],[(24,false),(25,false),(28,false),(29,false)],[(26,false),(27,false),(30,false),(31,false)],[(0,false),(1,false),(8,false),(9,false)],[(2,false),(3,false),(10,false),(11,false)],[(4,false),(5,false),(12,false),(13,false)],[(6,false),(7,false),(14,false),(15,false)],[(16,false),(17,false),(24,false),(25,false)],[(18,false),(19,false),(26,false),(27,false)],[(20,false),(21,false),(28,false),(29,false)],[(22,false),(23,false),(30,false),(31,false)],[(0,false),(1,false),(16,false),(17,false)],[(2,false),(3,false),(18,false),(19,false)],[(4,false),(5,false),(20,false),(21,false)],[(6,false),(7,false),(22,false),(23,false)],[(8,false),(9,false),(24,false),(25,false)]]
def block86 : Array (CNF.Clause Nat) :=
#[[(10,false),(11,false),(26,false),(27,false)],[(12,false),(13,false),(28,false),(29,false)],[(14,false),(15,false),(30,false),(31,false)],[(0,false),(2,false),(4,false),(6,false)],[(1,false),(3,false),(5,false),(7,false)],[(8,false),(10,false),(12,false),(14,false)],[(9,false),(11,false),(13,false),(15,false)],[(16,false),(18,false),(20,false),(22,false)],[(17,false),(19,false),(21,false),(23,false)],[(24,false),(26,false),(28,false),(30,false)],[(25,false),(27,false),(29,false),(31,false)],[(0,false),(2,false),(8,false),(10,false)],[(1,false),(3,false),(9,false),(11,false)],[(4,false),(6,false),(12,false),(14,false)],[(5,false),(7,false),(13,false),(15,false)],[(16,false),(18,false),(24,false),(26,false)],[(17,false),(19,false),(25,false),(27,false)],[(20,false),(22,false),(28,false),(30,false)],[(21,false),(23,false),(29,false),(31,false)],[(0,false),(2,false),(16,false),(18,false)],[(1,false),(3,false),(17,false),(19,false)],[(4,false),(6,false),(20,false),(22,false)],[(5,false),(7,false),(21,false),(23,false)],[(8,false),(10,false),(24,false),(26,false)],[(9,false),(11,false),(25,false),(27,false)],[(12,false),(14,false),(28,false),(30,false)],[(13,false),(15,false),(29,false),(31,false)],[(0,false),(4,false),(8,false),(12,false)],[(1,false),(5,false),(9,false),(13,false)],[(2,false),(6,false),(10,false),(14,false)],[(3,false),(7,false),(11,false),(15,false)],[(16,false),(20,false),(24,false),(28,false)],[(17,false),(21,false),(25,false),(29,false)],[(18,false),(22,false),(26,false),(30,false)],[(19,false),(23,false),(27,false),(31,false)],[(0,false),(4,false),(16,false),(20,false)],[(1,false),(5,false),(17,false),(21,false)],[(2,false),(6,false),(18,false),(22,false)],[(3,false),(7,false),(19,false),(23,false)],[(8,false),(12,false),(24,false),(28,false)]]
def block87 : Array (CNF.Clause Nat) :=
#[[(9,false),(13,false),(25,false),(29,false)],[(10,false),(14,false),(26,false),(30,false)],[(11,false),(15,false),(27,false),(31,false)],[(0,false),(8,false),(16,false),(24,false)],[(1,false),(9,false),(17,false),(25,false)],[(2,false),(10,false),(18,false),(26,false)],[(3,false),(11,false),(19,false),(27,false)],[(4,false),(12,false),(20,false),(28,false)],[(5,false),(13,false),(21,false),(29,false)],[(6,false),(14,false),(22,false),(30,false)],[(7,false),(15,false),(23,false),(31,false)]]
def problem : CNF Nat := ⟨block0 ++ block1 ++ block2 ++ block3 ++ block4 ++ block5 ++ block6 ++ block7 ++ block8 ++ block9 ++ block10 ++ block11 ++ block12 ++ block13 ++ block14 ++ block15 ++ block16 ++ block17 ++ block18 ++ block19 ++ block20 ++ block21 ++ block22 ++ block23 ++ block24 ++ block25 ++ block26 ++ block27 ++ block28 ++ block29 ++ block30 ++ block31 ++ block32 ++ block33 ++ block34 ++ block35 ++ block36 ++ block37 ++ block38 ++ block39 ++ block40 ++ block41 ++ block42 ++ block43 ++ block44 ++ block45 ++ block46 ++ block47 ++ block48 ++ block49 ++ block50 ++ block51 ++ block52 ++ block53 ++ block54 ++ block55 ++ block56 ++ block57 ++ block58 ++ block59 ++ block60 ++ block61 ++ block62 ++ block63 ++ block64 ++ block65 ++ block66 ++ block67 ++ block68 ++ block69 ++ block70 ++ block71 ++ block72 ++ block73 ++ block74 ++ block75 ++ block76 ++ block77 ++ block78 ++ block79 ++ block80 ++ block81 ++ block82 ++ block83 ++ block84 ++ block85 ++ block86 ++ block87⟩

private theorem step3493 (a : Nat → Bool) : (a 0 = true) → (a 3 = true) → (a 0 = false ∨ a 3 = false ∨ a 33 = true) → (a 33 = true) := by
  intros
  grind
private theorem step3497 (a : Nat → Bool) : (a 33 = true) → (a 33 = false ∨ a 37 = true) → (a 37 = true) := by
  intros
  grind
private theorem step3508 (a : Nat → Bool) : (a 37 = true) → (a 37 = false ∨ a 46 = false ∨ a 52 = true) → (a 46 = false ∨ a 52 = true) := by
  intros
  grind
private theorem step3529 (a : Nat → Bool) : (a 1 = true) → (a 1 = false ∨ a 89 = true) → (a 89 = true) := by
  intros
  grind
private theorem step3531 (a : Nat → Bool) : (a 7 = true) → (a 7 = false ∨ a 91 = true) → (a 91 = true) := by
  intros
  grind
private theorem step3534 (a : Nat → Bool) : (a 89 = true) → (a 91 = true) → (a 89 = false ∨ a 91 = false ∨ a 94 = true) → (a 94 = true) := by
  intros
  grind
private theorem step3544 (a : Nat → Bool) : (a 94 = true) → (a 94 = false ∨ a 102 = false ∨ a 108 = true) → (a 102 = false ∨ a 108 = true) := by
  intros
  grind
private theorem step3566 (a : Nat → Bool) : (a 0 = true) → (a 1 = true) → (a 150 = false) → (a 0 = false ∨ a 1 = false ∨ a 145 = true ∨ a 150 = true) → (a 145 = true) := by
  intros
  grind
private theorem step3567 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 146 = false) → (a 146 = false) := by
  intros
  grind
private theorem step3568 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 147 = false) → (a 147 = false) := by
  intros
  grind
private theorem step3569 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 148 = false) → (a 148 = false) := by
  intros
  grind
private theorem step3570 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 149 = false) → (a 149 = false) := by
  intros
  grind
private theorem step3571 (a : Nat → Bool) : (a 0 = true) → (a 146 = false) → (a 156 = false) → (a 0 = false ∨ a 2 = false ∨ a 146 = true ∨ a 156 = true) → (a 2 = false) := by
  intros
  grind
private theorem step3572 (a : Nat → Bool) : (a 2 = false) → (a 2 = true ∨ a 90 = false) → (a 90 = false) := by
  intros
  grind
private theorem step3574 (a : Nat → Bool) : (a 0 = true) → (a 147 = false) → (a 167 = false) → (a 0 = false ∨ a 4 = false ∨ a 147 = true ∨ a 167 = true) → (a 4 = false) := by
  intros
  grind
private theorem step3575 (a : Nat → Bool) : (a 4 = false) → (a 4 = true ∨ a 92 = false) → (a 92 = false) := by
  intros
  grind
private theorem step3576 (a : Nat → Bool) : (a 92 = false) → (a 90 = false) → (a 90 = true ∨ a 92 = true ∨ a 95 = false) → (a 95 = false) := by
  intros
  grind
private theorem step3580 (a : Nat → Bool) : (a 0 = true) → (a 148 = false) → (a 188 = false) → (a 0 = false ∨ a 8 = false ∨ a 148 = true ∨ a 188 = true) → (a 8 = false) := by
  intros
  grind
private theorem step3586 (a : Nat → Bool) : (a 0 = true) → (a 149 = false) → (a 229 = false) → (a 0 = false ∨ a 16 = false ∨ a 149 = true ∨ a 229 = true) → (a 16 = false) := by
  intros
  grind
private theorem step3589 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 161 = false) → (a 161 = false) := by
  intros
  grind
private theorem step3590 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 172 = false) → (a 172 = false) := by
  intros
  grind
private theorem step3591 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 193 = false) → (a 193 = false) := by
  intros
  grind
private theorem step3592 (a : Nat → Bool) : (a 145 = true) → (a 145 = false ∨ a 234 = false) → (a 234 = false) := by
  intros
  grind
private theorem step3593 (a : Nat → Bool) : (a 1 = true) → (a 3 = true) → (a 161 = false) → (a 1 = false ∨ a 3 = false ∨ a 151 = true ∨ a 161 = true) → (a 151 = true) := by
  intros
  grind
private theorem step3594 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 152 = false) → (a 152 = false) := by
  intros
  grind
private theorem step3595 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 153 = false) → (a 153 = false) := by
  intros
  grind
private theorem step3596 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 154 = false) → (a 154 = false) := by
  intros
  grind
private theorem step3597 (a : Nat → Bool) : (a 1 = true) → (a 152 = false) → (a 172 = false) → (a 1 = false ∨ a 5 = false ∨ a 152 = true ∨ a 172 = true) → (a 5 = false) := by
  intros
  grind
private theorem step3598 (a : Nat → Bool) : (a 5 = false) → (a 5 = true ∨ a 35 = false) → (a 35 = false) := by
  intros
  grind
private theorem step3599 (a : Nat → Bool) : (a 35 = false) → (a 35 = true ∨ a 39 = false) → (a 39 = false) := by
  intros
  grind
private theorem step3603 (a : Nat → Bool) : (a 1 = true) → (a 153 = false) → (a 193 = false) → (a 1 = false ∨ a 9 = false ∨ a 153 = true ∨ a 193 = true) → (a 9 = false) := by
  intros
  grind
private theorem step3604 (a : Nat → Bool) : (a 9 = false) → (a 9 = true ∨ a 41 = false) → (a 41 = false) := by
  intros
  grind
private theorem step3605 (a : Nat → Bool) : (a 41 = false) → (a 41 = true ∨ a 47 = false) → (a 47 = false) := by
  intros
  grind
private theorem step3609 (a : Nat → Bool) : (a 1 = true) → (a 154 = false) → (a 234 = false) → (a 1 = false ∨ a 17 = false ∨ a 154 = true ∨ a 234 = true) → (a 17 = false) := by
  intros
  grind
private theorem step3610 (a : Nat → Bool) : (a 17 = false) → (a 17 = true ∨ a 57 = false) → (a 57 = false) := by
  intros
  grind
private theorem step3611 (a : Nat → Bool) : (a 57 = false) → (a 57 = true ∨ a 63 = false) → (a 63 = false) := by
  intros
  grind
private theorem step3614 (a : Nat → Bool) : (a 2 = false) → (a 158 = false ∨ a 2 = true) → (a 158 = false) := by
  intros
  grind
private theorem step3615 (a : Nat → Bool) : (a 2 = false) → (a 159 = false ∨ a 2 = true) → (a 159 = false) := by
  intros
  grind
private theorem step3616 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 182 = false) → (a 182 = false) := by
  intros
  grind
private theorem step3617 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 203 = false) → (a 203 = false) := by
  intros
  grind
private theorem step3618 (a : Nat → Bool) : (a 151 = true) → (a 151 = false ∨ a 244 = false) → (a 244 = false) := by
  intros
  grind
private theorem step3620 (a : Nat → Bool) : (a 3 = true) → (a 7 = true) → (a 182 = false) → (a 3 = false ∨ a 7 = false ∨ a 162 = true ∨ a 182 = true) → (a 162 = true) := by
  intros
  grind
private theorem step3621 (a : Nat → Bool) : (a 162 = true) → (a 162 = false ∨ a 163 = false) → (a 163 = false) := by
  intros
  grind
private theorem step3622 (a : Nat → Bool) : (a 162 = true) → (a 162 = false ∨ a 164 = false) → (a 164 = false) := by
  intros
  grind
private theorem step3623 (a : Nat → Bool) : (a 3 = true) → (a 163 = false) → (a 203 = false) → (a 3 = false ∨ a 11 = false ∨ a 163 = true ∨ a 203 = true) → (a 11 = false) := by
  intros
  grind
private theorem step3624 (a : Nat → Bool) : (a 11 = false) → (a 8 = false) → (a 8 = true ∨ a 11 = true ∨ a 97 = false) → (a 97 = false) := by
  intros
  grind
private theorem step3625 (a : Nat → Bool) : (a 97 = false) → (a 97 = true ∨ a 103 = false) → (a 103 = false) := by
  intros
  grind
private theorem step3626 (a : Nat → Bool) : (a 103 = false) → (a 95 = false) → (a 95 = true ∨ a 103 = true ∨ a 109 = false) → (a 109 = false) := by
  intros
  grind
private theorem step3627 (a : Nat → Bool) : (a 109 = false) → (a 143 = true) → (a 109 = true ∨ a 131 = true ∨ a 143 = false) → (a 131 = true) := by
  intros
  grind
private theorem step3629 (a : Nat → Bool) : (a 3 = true) → (a 164 = false) → (a 244 = false) → (a 3 = false ∨ a 19 = false ∨ a 164 = true ∨ a 244 = true) → (a 19 = false) := by
  intros
  grind
private theorem step3630 (a : Nat → Bool) : (a 19 = false) → (a 16 = false) → (a 16 = true ∨ a 19 = true ∨ a 113 = false) → (a 113 = false) := by
  intros
  grind
private theorem step3631 (a : Nat → Bool) : (a 113 = false) → (a 113 = true ∨ a 119 = false) → (a 119 = false) := by
  intros
  grind
private theorem step3632 (a : Nat → Bool) : (a 119 = false) → (a 131 = true) → (a 119 = true ∨ a 125 = true ∨ a 131 = false) → (a 125 = true) := by
  intros
  grind
private theorem step3635 (a : Nat → Bool) : (a 4 = false) → (a 168 = false ∨ a 4 = true) → (a 168 = false) := by
  intros
  grind
private theorem step3636 (a : Nat → Bool) : (a 4 = false) → (a 169 = false ∨ a 4 = true) → (a 169 = false) := by
  intros
  grind
private theorem step3639 (a : Nat → Bool) : (a 5 = false) → (a 173 = false ∨ a 5 = true) → (a 173 = false) := by
  intros
  grind
private theorem step3640 (a : Nat → Bool) : (a 5 = false) → (a 174 = false ∨ a 5 = true) → (a 174 = false) := by
  intros
  grind
private theorem step3642 (a : Nat → Bool) : (a 7 = true) → (a 6 = false ∨ a 7 = false ∨ a 175 = true ∨ a 180 = true) → (a 6 = false ∨ a 175 = true ∨ a 180 = true) := by
  intros
  grind
private theorem step3645 (a : Nat → Bool) : (a 7 = true) → (a 6 = false ∨ a 7 = false ∨ a 14 = false ∨ a 22 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) := by
  intros
  grind
private theorem step3646 (a : Nat → Bool) : (a 162 = true) → (a 175 = false ∨ a 162 = false) → (a 175 = false) := by
  intros
  grind
private theorem step3647 (a : Nat → Bool) : (a 162 = true) → (a 162 = false ∨ a 223 = false) → (a 223 = false) := by
  intros
  grind
private theorem step3648 (a : Nat → Bool) : (a 162 = true) → (a 162 = false ∨ a 264 = false) → (a 264 = false) := by
  intros
  grind
private theorem step3650 (a : Nat → Bool) : (a 7 = true) → (a 223 = false) → (a 7 = false ∨ a 15 = false ∨ a 183 = true ∨ a 223 = true) → (a 15 = false ∨ a 183 = true) := by
  intros
  grind
private theorem step3651 (a : Nat → Bool) : (a 7 = true) → (a 264 = false) → (a 7 = false ∨ a 23 = false ∨ a 184 = true ∨ a 264 = true) → (a 23 = false ∨ a 184 = true) := by
  intros
  grind
private theorem step3652 (a : Nat → Bool) : (a 7 = true) → (a 3 = true) → (a 7 = false ∨ a 6 = false ∨ a 3 = false ∨ a 15 = false) → (a 6 = false ∨ a 15 = false) := by
  intros
  grind
private theorem step3653 (a : Nat → Bool) : (a 7 = true) → (a 3 = true) → (a 7 = false ∨ a 6 = false ∨ a 3 = false ∨ a 23 = false) → (a 6 = false ∨ a 23 = false) := by
  intros
  grind
private theorem step3655 (a : Nat → Bool) : (a 7 = true) → (a 3 = true) → (a 7 = false ∨ a 3 = false ∨ a 15 = false ∨ a 23 = false) → (a 15 = false ∨ a 23 = false) := by
  intros
  grind
private theorem step3657 (a : Nat → Bool) : (a 8 = false) → (a 186 = false ∨ a 8 = true) → (a 186 = false) := by
  intros
  grind
private theorem step3658 (a : Nat → Bool) : (a 8 = false) → (a 187 = false ∨ a 8 = true) → (a 187 = false) := by
  intros
  grind
private theorem step3659 (a : Nat → Bool) : (a 8 = false) → (a 189 = false ∨ a 8 = true) → (a 189 = false) := by
  intros
  grind
private theorem step3662 (a : Nat → Bool) : (a 9 = false) → (a 192 = false ∨ a 9 = true) → (a 192 = false) := by
  intros
  grind
private theorem step3663 (a : Nat → Bool) : (a 9 = false) → (a 194 = false ∨ a 9 = true) → (a 194 = false) := by
  intros
  grind
private theorem step3664 (a : Nat → Bool) : (a 186 = false) → (a 158 = false) → (a 10 = false ∨ a 200 = true ∨ a 186 = true ∨ a 217 = true ∨ a 158 = true ∨ a 279 = true) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) := by
  intros
  grind
private theorem step3668 (a : Nat → Bool) : (a 11 = false) → (a 200 = false ∨ a 11 = true) → (a 200 = false) := by
  intros
  grind
private theorem step3671 (a : Nat → Bool) : (a 11 = false) → (a 204 = false ∨ a 11 = true) → (a 204 = false) := by
  intros
  grind
private theorem step3672 (a : Nat → Bool) : (a 187 = false) → (a 168 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 187 = true ∨ a 168 = true ∨ a 289 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) := by
  intros
  grind
private theorem step3675 (a : Nat → Bool) : (a 192 = false) → (a 173 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 192 = true ∨ a 173 = true ∨ a 294 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) := by
  intros
  grind
private theorem step3680 (a : Nat → Bool) : (a 7 = true) → (a 15 = false ∨ a 14 = false ∨ a 13 = false ∨ a 7 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) := by
  intros
  grind
private theorem step3681 (a : Nat → Bool) : (a 7 = true) → (a 15 = false ∨ a 14 = false ∨ a 7 = false ∨ a 31 = false) → (a 15 = false ∨ a 14 = false ∨ a 31 = false) := by
  intros
  grind
private theorem step3682 (a : Nat → Bool) : (a 7 = true) → (a 15 = false ∨ a 13 = false ∨ a 7 = false ∨ a 31 = false) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) := by
  intros
  grind
private theorem step3684 (a : Nat → Bool) : (a 16 = false) → (a 226 = false ∨ a 16 = true) → (a 226 = false) := by
  intros
  grind
private theorem step3685 (a : Nat → Bool) : (a 16 = false) → (a 227 = false ∨ a 16 = true) → (a 227 = false) := by
  intros
  grind
private theorem step3686 (a : Nat → Bool) : (a 16 = false) → (a 228 = false ∨ a 16 = true) → (a 228 = false) := by
  intros
  grind
private theorem step3689 (a : Nat → Bool) : (a 17 = false) → (a 232 = false ∨ a 17 = true) → (a 232 = false) := by
  intros
  grind
private theorem step3690 (a : Nat → Bool) : (a 17 = false) → (a 233 = false ∨ a 17 = true) → (a 233 = false) := by
  intros
  grind
private theorem step3691 (a : Nat → Bool) : (a 226 = false) → (a 159 = false) → (a 18 = false ∨ a 240 = true ∨ a 226 = true ∨ a 257 = true ∨ a 278 = true ∨ a 159 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) := by
  intros
  grind
private theorem step3695 (a : Nat → Bool) : (a 19 = false) → (a 240 = false ∨ a 19 = true) → (a 240 = false) := by
  intros
  grind
private theorem step3698 (a : Nat → Bool) : (a 19 = false) → (a 243 = false ∨ a 19 = true) → (a 243 = false) := by
  intros
  grind
private theorem step3699 (a : Nat → Bool) : (a 227 = false) → (a 169 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 227 = true ∨ a 288 = true ∨ a 169 = true) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) := by
  intros
  grind
private theorem step3702 (a : Nat → Bool) : (a 232 = false) → (a 174 = false) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 232 = true ∨ a 293 = true ∨ a 174 = true) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) := by
  intros
  grind
private theorem step3707 (a : Nat → Bool) : (a 7 = true) → (a 23 = false ∨ a 22 = false ∨ a 21 = false ∨ a 7 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) := by
  intros
  grind
private theorem step3708 (a : Nat → Bool) : (a 7 = true) → (a 23 = false ∨ a 22 = false ∨ a 31 = false ∨ a 7 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) := by
  intros
  grind
private theorem step3709 (a : Nat → Bool) : (a 7 = true) → (a 23 = false ∨ a 21 = false ∨ a 31 = false ∨ a 7 = false) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) := by
  intros
  grind
private theorem step3710 (a : Nat → Bool) : (a 228 = false) → (a 189 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true ∨ a 228 = true ∨ a 189 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) := by
  intros
  grind
private theorem step3713 (a : Nat → Bool) : (a 233 = false) → (a 194 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true ∨ a 233 = true ∨ a 194 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) := by
  intros
  grind
private theorem step3716 (a : Nat → Bool) : (a 243 = false) → (a 204 = false) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true ∨ a 243 = true ∨ a 204 = true) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) := by
  intros
  grind
private theorem step3719 (a : Nat → Bool) : (a 145 = true) → (a 305 = false) → (a 145 = false ∨ a 305 = true ∨ a 308 = false) → (a 308 = false) := by
  intros
  grind
private theorem step3723 (a : Nat → Bool) : (a 151 = true) → (a 308 = false) → (a 151 = false ∨ a 308 = true ∨ a 314 = true) → (a 314 = true) := by
  intros
  grind
private theorem step3726 (a : Nat → Bool) : (a 162 = true) → (a 314 = true) → (a 162 = false ∨ a 314 = false ∨ a 326 = true) → (a 326 = true) := by
  intros
  grind
private theorem step3730 (a : Nat → Bool) : (a 326 = true) → (a 180 = false ∨ a 326 = false ∨ a 323 = false) → (a 180 = false ∨ a 323 = false) := by
  intros
  grind
private theorem step3736 (a : Nat → Bool) : (a 326 = true) → (a 184 = false ∨ a 326 = false ∨ a 374 = false) → (a 184 = false ∨ a 374 = false) := by
  intros
  grind
private theorem step3742 (a : Nat → Bool) : (a 39 = false) → (a 47 = false) → (a 41 = false) → (a 5 = false) → (a 39 = true ∨ a 46 = true ∨ a 53 = false) → (a 38 = true ∨ a 47 = true ∨ a 53 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 34 = true ∨ a 38 = false) → (a 15 = true ∨ a 43 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 6 = false ∨ a 15 = false) → (a 53 = false) := by
  intros
  grind
private theorem step3743 (a : Nat → Bool) : (a 53 = false) → (a 87 = true) → (a 53 = true ∨ a 74 = true ∨ a 87 = false) → (a 74 = true) := by
  intros
  grind
private theorem step3745 (a : Nat → Bool) : (a 63 = false) → (a 74 = true) → (a 87 = true) → (a 57 = false) → (a 5 = false) → (a 41 = false) → (a 63 = true ∨ a 68 = true ∨ a 75 = false) → (a 62 = true ∨ a 68 = true ∨ a 74 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 23 = true ∨ a 59 = false) → (a 6 = false ∨ a 23 = false) → (a 15 = false ∨ a 23 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 68 = true) := by
  intros
  grind
private theorem step3759 (a : Nat → Bool) : (a 39 = false) → (a 41 = false) → (a 9 = false) → (a 5 = false) → (a 200 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 15 = true ∨ a 43 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 34 = true ∨ a 38 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 10 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 279 = false ∨ a 26 = true) → (a 14 = false ∨ a 12 = false ∨ a 10 = false ∨ a 6 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 217 = false ∨ a 14 = true) → (a 15 = true ∨ a 52 = false ∨ a 24 = false ∨ a 27 = false) := by
  intros
  grind
private theorem step3762 (a : Nat → Bool) : (a 275 = false ∨ a 278 = false) → (a 278 = false ∨ a 26 = true) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 271 = false ∨ a 380 = false ∨ a 386 = false) → (a 280 = false ∨ a 386 = true ∨ a 383 = false) → (a 278 = false ∨ a 302 = true ∨ a 27 = false ∨ a 380 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3763 (a : Nat → Bool) : (a 175 = false) → (a 179 = false ∨ a 6 = true) → (a 179 = false ∨ a 323 = true ∨ a 371 = false) → (a 6 = false ∨ a 175 = true ∨ a 180 = true) → (a 180 = false ∨ a 323 = false) → (a 179 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3767 (a : Nat → Bool) : (a 200 = false) → (a 199 = false ∨ a 10 = true) → (a 199 = false ∨ a 279 = false) → (a 199 = false ∨ a 335 = true ∨ a 383 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 217 = false ∨ a 347 = false ∨ a 335 = false) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3771 (a : Nat → Bool) : (a 245 = false ∨ a 246 = false) → (a 246 = false ∨ a 365 = true ∨ a 371 = false) → (a 20 = false ∨ a 21 = false ∨ a 245 = true ∨ a 250 = true) → (a 250 = false ∨ a 368 = false ∨ a 365 = false) → (a 246 = false ∨ a 20 = false ∨ a 21 = false ∨ a 368 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3772 (a : Nat → Bool) : (a 179 = false ∨ a 371 = false) → (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 246 = false ∨ a 20 = false ∨ a 21 = false ∨ a 368 = false ∨ a 371 = false) → (a 260 = false ∨ a 23 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 116 = false ∨ a 58 = false ∨ a 237 = true ∨ a 298 = true ∨ a 368 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3776 (a : Nat → Bool) : (a 260 = false ∨ a 23 = true) → (a 260 = false ∨ a 374 = true ∨ a 371 = false) → (a 23 = false ∨ a 184 = true) → (a 184 = false ∨ a 374 = false) → (a 260 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3785 (a : Nat → Bool) : (a 125 = true) → (a 131 = true) → (a 119 = false) → (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 25 = true ∨ a 122 = false) → (a 121 = true ∨ a 123 = true ∨ a 125 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 22 = true ∨ a 116 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 123 = true ∨ a 25 = true ∨ a 30 = false) := by
  intros
  grind
private theorem step3787 (a : Nat → Bool) : (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 261 = false ∨ a 23 = true) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) := by
  intros
  grind
private theorem step3790 (a : Nat → Bool) : (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 113 = false) → (a 124 = true ∨ a 128 = false) → (a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 21 = false) → (a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 13 = false) → (a 21 = true ∨ a 116 = false) → (a 13 = true ∨ a 100 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 26 = true ∨ a 122 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 28 = false ∨ a 25 = false ∨ a 124 = true ∨ a 29 = false ∨ a 30 = false) := by
  intros
  grind
private theorem step3791 (a : Nat → Bool) : (a 113 = false) → (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 123 = true ∨ a 127 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 26 = true ∨ a 122 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 118 = true ∨ a 123 = true ∨ a 25 = false ∨ a 29 = false ∨ a 30 = false) := by
  intros
  grind
private theorem step3793 (a : Nat → Bool) : (a 245 = false ∨ a 20 = true) → (a 245 = false ∨ a 250 = false) → (a 245 = false ∨ a 365 = true ∨ a 368 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 256 = false ∨ a 371 = false ∨ a 365 = false) → (a 245 = false ∨ a 288 = true ∨ a 368 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3794 (a : Nat → Bool) : (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 205 = false ∨ a 206 = false) → (a 205 = false ∨ a 12 = true) → (a 205 = false ∨ a 341 = true ∨ a 344 = false) → (a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true) → (a 216 = false ∨ a 347 = false ∨ a 341 = false) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) := by
  intros
  grind
private theorem step3798 (a : Nat → Bool) : (a 113 = false) → (a 124 = true ∨ a 128 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 22 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 26 = true ∨ a 122 = false) → (a 245 = true ∨ a 124 = true ∨ a 28 = false ∨ a 132 = false ∨ a 293 = true ∨ a 30 = false ∨ a 261 = true) := by
  intros
  grind
private theorem step3808 (a : Nat → Bool) : (a 260 = false ∨ a 371 = false) → (a 179 = false ∨ a 371 = false) → (a 22 = true ∨ a 116 = false) → (a 116 = false ∨ a 58 = false ∨ a 237 = true ∨ a 298 = true ∨ a 368 = false ∨ a 371 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 20 = false ∨ a 58 = true) → (a 246 = false ∨ a 20 = true) → (a 116 = false ∨ a 237 = true ∨ a 298 = true ∨ a 368 = false ∨ a 371 = false) := by
  intros
  grind
private theorem step3817 (a : Nat → Bool) : (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 26 = true ∨ a 122 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 13 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 13 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 124 = true ∨ a 28 = false ∨ a 29 = false ∨ a 118 = true ∨ a 26 = true) := by
  intros
  grind
private theorem step3827 (a : Nat → Bool) : (a 265 = false ∨ a 24 = true) → (a 265 = false ∨ a 377 = true ∨ a 380 = false) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 276 = false ∨ a 383 = false ∨ a 377 = false) → (a 265 = false ∨ a 26 = false ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3828 (a : Nat → Bool) : (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 386 = true ∨ a 380 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 383 = false ∨ a 386 = false) → (a 281 = false ∨ a 26 = false ∨ a 280 = true ∨ a 380 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3830 (a : Nat → Bool) : (a 240 = false) → (a 237 = false ∨ a 18 = true) → (a 237 = false ∨ a 359 = true ∨ a 371 = false) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 278 = false ∨ a 383 = false ∨ a 359 = false) → (a 237 = false ∨ a 257 = true ∨ a 371 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3831 (a : Nat → Bool) : (a 131 = true) → (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 29 = false ∨ a 28 = false ∨ a 21 = false ∨ a 13 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 127 = true ∨ a 28 = false ∨ a 29 = false ∨ a 22 = true ∨ a 118 = true) := by
  intros
  grind
private theorem step3832 (a : Nat → Bool) : (a 97 = false) → (a 113 = false) → (a 95 = false) → (a 143 = true) → (a 122 = true ∨ a 128 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 31 = true ∨ a 124 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 21 = false) → (a 13 = true ∨ a 100 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 122 = true ∨ a 127 = false ∨ a 28 = false ∨ a 29 = false ∨ a 22 = true) := by
  intros
  grind
private theorem step3837 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 26 = true ∨ a 122 = false) → (a 265 = false ∨ a 26 = false ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 281 = false ∨ a 26 = false ∨ a 280 = true ∨ a 380 = false ∨ a 383 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3840 (a : Nat → Bool) : (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 28 = true ∨ a 124 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 14 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 14 = true ∨ a 100 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 122 = true ∨ a 26 = false ∨ a 118 = true ∨ a 28 = true ∨ a 30 = false) := by
  intros
  grind
private theorem step3844 (a : Nat → Bool) : (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 28 = false ∨ a 29 = false ∨ a 30 = false ∨ a 31 = false) → (a 31 = true ∨ a 124 = false) → (a 28 = false ∨ a 25 = false ∨ a 124 = true ∨ a 29 = false ∨ a 30 = false) → (a 25 = true ∨ a 122 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 29 = false ∨ a 28 = false ∨ a 21 = false ∨ a 13 = false) → (a 30 = false ∨ a 28 = false ∨ a 22 = false ∨ a 14 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 116 = false ∨ a 28 = false ∨ a 29 = false ∨ a 30 = false) := by
  intros
  grind
private theorem step3845 (a : Nat → Bool) : (a 113 = false) → (a 28 = false ∨ a 25 = false ∨ a 124 = true ∨ a 29 = false ∨ a 30 = false) → (a 25 = true ∨ a 122 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 116 = false ∨ a 28 = false ∨ a 29 = false ∨ a 30 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 127 = true ∨ a 28 = false ∨ a 29 = false ∨ a 22 = true ∨ a 118 = true) → (a 124 = true ∨ a 28 = false ∨ a 29 = false ∨ a 118 = true ∨ a 26 = true) → (a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 22 = false) → (a 124 = true ∨ a 29 = false ∨ a 30 = false ∨ a 28 = false) := by
  intros
  grind
private theorem step3846 (a : Nat → Bool) : (a 28 = false ∨ a 29 = false ∨ a 30 = false ∨ a 31 = false) → (a 31 = true ∨ a 124 = false) → (a 124 = true ∨ a 29 = false ∨ a 30 = false ∨ a 28 = false) → (a 28 = false ∨ a 29 = false ∨ a 30 = false) := by
  intros
  grind
private theorem step3850 (a : Nat → Bool) : (a 113 = false) → (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 28 = true ∨ a 124 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) → (a 261 = false ∨ a 23 = true) → (a 245 = true ∨ a 122 = true ∨ a 293 = true ∨ a 30 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3853 (a : Nat → Bool) : (a 119 = false) → (a 143 = true) → (a 97 = false) → (a 95 = false) → (a 123 = true ∨ a 25 = true ∨ a 30 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 13 = true ∨ a 100 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 123 = true ∨ a 122 = true ∨ a 21 = false ∨ a 29 = false ∨ a 30 = false) := by
  intros
  grind
private theorem step3857 (a : Nat → Bool) : (a 237 = false ∨ a 257 = false) → (a 237 = false ∨ a 257 = true ∨ a 371 = false ∨ a 383 = false) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3858 (a : Nat → Bool) : (a 240 = false) → (a 238 = false ∨ a 18 = true) → (a 238 = false ∨ a 278 = false) → (a 238 = false ∨ a 359 = true ∨ a 383 = false) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 257 = false ∨ a 371 = false ∨ a 359 = false) → (a 238 = false ∨ a 371 = false ∨ a 383 = false) := by
  intros
  grind
private theorem step3862 (a : Nat → Bool) : (a 22 = true ∨ a 116 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 245 = false ∨ a 246 = false) → (a 116 = false ∨ a 293 = true ∨ a 298 = true ∨ a 237 = true ∨ a 260 = true ∨ a 179 = true) := by
  intros
  grind
private theorem step3867 (a : Nat → Bool) : (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 12 = false ∨ a 13 = false ∨ a 14 = false ∨ a 28 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 205 = false ∨ a 12 = true) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 100 = false ∨ a 294 = true ∨ a 28 = false) := by
  intros
  grind
private theorem step3869 (a : Nat → Bool) : (a 113 = false) → (a 30 = false ∨ a 28 = false ∨ a 22 = false ∨ a 14 = false) → (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 14 = false) → (a 22 = true ∨ a 116 = false) → (a 31 = true ∨ a 124 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 14 = false ∨ a 30 = false ∨ a 132 = false ∨ a 122 = true ∨ a 28 = false) := by
  intros
  grind
private theorem step3878 (a : Nat → Bool) : (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 220 = false ∨ a 15 = true) → (a 197 = false ∨ a 199 = false) → (a 199 = false ∨ a 10 = true) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 205 = false ∨ a 206 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 293 = false ∨ a 294 = false) → (a 116 = false ∨ a 293 = true ∨ a 298 = true ∨ a 237 = true ∨ a 260 = true ∨ a 179 = true) → (a 237 = false ∨ a 18 = true) → (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 199 = false ∨ a 64 = false ∨ a 179 = true ∨ a 178 = true ∨ a 26 = false ∨ a 14 = false ∨ a 13 = false ∨ a 299 = true ∨ a 298 = true ∨ a 260 = true ∨ a 116 = false) := by
  intros
  grind
private theorem step3879 (a : Nat → Bool) : (a 57 = false) → (a 125 = true) → (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 5 = false) → (a 41 = false) → (a 87 = true) → (a 121 = true ∨ a 123 = true ∨ a 125 = false) → (a 21 = true ∨ a 116 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 23 = true ∨ a 59 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 260 = false ∨ a 23 = true) → (a 123 = true ∨ a 122 = true ∨ a 21 = false ∨ a 29 = false ∨ a 30 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 30 = true ∨ a 67 = false) → (a 297 = false ∨ a 30 = true) → (a 298 = false ∨ a 30 = true) → (a 299 = false ∨ a 30 = true) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 15 = true ∨ a 43 = false) → (a 220 = false ∨ a 15 = true) → (a 221 = false ∨ a 15 = true) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 178 = false ∨ a 6 = true) → (a 179 = false ∨ a 6 = true) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 199 = false ∨ a 64 = false ∨ a 179 = true ∨ a 178 = true ∨ a 26 = false ∨ a 14 = false ∨ a 13 = false ∨ a 299 = true ∨ a 298 = true ∨ a 260 = true ∨ a 116 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 237 = false ∨ a 238 = false) → (a 238 = false ∨ a 18 = true) → (a 116 = false ∨ a 293 = true ∨ a 298 = true ∨ a 237 = true ∨ a 260 = true ∨ a 179 = true) → (a 293 = false ∨ a 294 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 205 = false ∨ a 206 = false) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 197 = false ∨ a 10 = true) → (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 122 = true ∨ a 123 = true ∨ a 116 = false ∨ a 22 = false ∨ a 29 = false ∨ a 280 = true ∨ a 266 = true) := by
  intros
  grind
private theorem step3887 (a : Nat → Bool) : (a 113 = false) → (a 131 = true) → (a 28 = true ∨ a 124 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 288 = false ∨ a 28 = true) → (a 22 = true ∨ a 116 = false) → (a 256 = false ∨ a 22 = true) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) → (a 261 = false ∨ a 23 = true) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) → (a 245 = false ∨ a 20 = true) → (a 245 = false ∨ a 250 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 22 = true ∨ a 28 = true ∨ a 122 = true ∨ a 293 = true) := by
  intros
  grind
private theorem step3889 (a : Nat → Bool) : (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 263 = false ∨ a 23 = true) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 224 = false ∨ a 15 = true) → (a 295 = false ∨ a 30 = true) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 100 = false ∨ a 31 = false ∨ a 22 = false ∨ a 282 = true ∨ a 291 = true) := by
  intros
  grind
private theorem step3891 (a : Nat → Bool) : (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 113 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 263 = false ∨ a 23 = true) → (a 100 = false ∨ a 31 = false ∨ a 22 = false ∨ a 282 = true ∨ a 291 = true) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 245 = false ∨ a 20 = true) → (a 245 = false ∨ a 250 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 256 = false ∨ a 258 = false) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 295 = false ∨ a 298 = false) → (a 295 = false ∨ a 30 = true) → (a 22 = false ∨ a 30 = false ∨ a 258 = true ∨ a 298 = true) → (a 31 = false ∨ a 22 = false ∨ a 127 = true ∨ a 288 = true ∨ a 282 = true ∨ a 293 = true ∨ a 291 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step3894 (a : Nat → Bool) : (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 20 = false ∨ a 21 = false ∨ a 22 = false ∨ a 28 = false) → (a 245 = false ∨ a 20 = true) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) := by
  intros
  grind
private theorem step3895 (a : Nat → Bool) : (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 22 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 295 = false ∨ a 30 = true) → (a 263 = false ∨ a 23 = true) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 22 = false ∨ a 31 = false ∨ a 28 = false ∨ a 282 = true ∨ a 291 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step3901 (a : Nat → Bool) : (a 74 = true) → (a 87 = true) → (a 5 = false) → (a 41 = false) → (a 56 = true ∨ a 62 = false) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 23 = true ∨ a 59 = false) → (a 6 = false ∨ a 23 = false) → (a 15 = false ∨ a 23 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 69 = true ∨ a 56 = true) := by
  intros
  grind
private theorem step3905 (a : Nat → Bool) : (a 113 = false) → (a 25 = false ∨ a 26 = false ∨ a 122 = true) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 25 = false) → (a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 21 = false) → (a 31 = true ∨ a 124 = false) → (a 21 = true ∨ a 116 = false) → (a 124 = true ∨ a 28 = false ∨ a 29 = false ∨ a 118 = true ∨ a 26 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 25 = false ∨ a 29 = false ∨ a 122 = true ∨ a 28 = false) := by
  intros
  grind
private theorem step3906 (a : Nat → Bool) : (a 113 = false) → (a 275 = false ∨ a 26 = true) → (a 31 = true ∨ a 124 = false) → (a 302 = false ∨ a 31 = true) → (a 124 = true ∨ a 28 = false ∨ a 29 = false ∨ a 118 = true ∨ a 26 = true) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 21 = true ∨ a 116 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 20 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 31 = true ∨ a 26 = true ∨ a 271 = true ∨ a 58 = false ∨ a 64 = false ∨ a 29 = false ∨ a 22 = false ∨ a 28 = false) := by
  intros
  grind
private theorem step3907 (a : Nat → Bool) : (a 97 = false) → (a 113 = false) → (a 95 = false) → (a 143 = true) → (a 271 = false ∨ a 25 = true) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 121 = true ∨ a 127 = false) → (a 31 = true ∨ a 26 = true ∨ a 271 = true ∨ a 58 = false ∨ a 64 = false ∨ a 29 = false ∨ a 22 = false ∨ a 28 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 21 = false) → (a 13 = true ∨ a 100 = false) → (a 21 = true ∨ a 116 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 26 = true ∨ a 25 = true ∨ a 58 = false ∨ a 64 = false ∨ a 29 = false ∨ a 22 = false ∨ a 28 = false) := by
  intros
  grind
private theorem step3908 (a : Nat → Bool) : (a 74 = true) → (a 87 = true) → (a 39 = false) → (a 41 = false) → (a 60 = true ∨ a 70 = true ∨ a 74 = false) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 69 = true ∨ a 56 = true) → (a 28 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = true ∨ a 59 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 20 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 31 = false ∨ a 29 = false ∨ a 27 = false ∨ a 15 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 31 = false ∨ a 70 = true ∨ a 29 = false ∨ a 56 = true ∨ a 22 = false ∨ a 28 = false) := by
  intros
  grind
private theorem step3909 (a : Nat → Bool) : (a 74 = true) → (a 87 = true) → (a 41 = false) → (a 60 = true ∨ a 70 = true ∨ a 74 = false) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 23 = true ∨ a 59 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 12 = true ∨ a 43 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 23 = true ∨ a 38 = true ∨ a 70 = true ∨ a 29 = false ∨ a 56 = true ∨ a 28 = false) := by
  intros
  grind
private theorem step3914 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 26 = true ∨ a 122 = false) → (a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 28 = false) → (a 122 = false ∨ a 24 = false ∨ a 28 = false) := by
  intros
  grind
private theorem step3923 (a : Nat → Bool) : (a 39 = false) → (a 5 = false) → (a 39 = true ∨ a 44 = true ∨ a 51 = false) → (a 40 = true ∨ a 42 = true ∨ a 44 = false) → (a 12 = true ∨ a 43 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 6 = false ∨ a 15 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) := by
  intros
  grind
private theorem step3934 (a : Nat → Bool) : (a 200 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 279 = false ∨ a 26 = true) → (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 10 = false ∨ a 64 = false ∨ a 217 = true ∨ a 18 = false) := by
  intros
  grind
private theorem step3935 (a : Nat → Bool) : (a 74 = true) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 119 = false) → (a 9 = false) → (a 39 = false) → (a 87 = true) → (a 6 = false ∨ a 15 = false) → (a 221 = false ∨ a 15 = true) → (a 15 = true ∨ a 43 = false) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 289 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 22 = false ∨ a 18 = false ∨ a 30 = false ∨ a 6 = false) → (a 14 = true ∨ a 100 = false) → (a 216 = false ∨ a 14 = true) → (a 217 = false ∨ a 14 = true) → (a 30 = true ∨ a 67 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 67 = true ∨ a 71 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 61 = true ∨ a 71 = true ∨ a 76 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 10 = false ∨ a 64 = false ∨ a 217 = true ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 205 = false ∨ a 210 = false) → (a 210 = false ∨ a 13 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 18 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 25 = false ∨ a 24 = false ∨ a 27 = false ∨ a 29 = false) → (a 294 = false ∨ a 29 = true) → (a 22 = false ∨ a 6 = false ∨ a 61 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3936 (a : Nat → Bool) : (a 9 = false) → (a 39 = false) → (a 87 = true) → (a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 24 = true ∨ a 65 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 27 = false ∨ a 67 = true ∨ a 26 = false ∨ a 43 = true ∨ a 61 = true ∨ a 18 = false) := by
  intros
  grind
private theorem step3937 (a : Nat → Bool) : (a 9 = false) → (a 87 = true) → (a 39 = false) → (a 27 = false ∨ a 67 = true ∨ a 26 = false ∨ a 43 = true ∨ a 61 = true ∨ a 18 = false) → (a 27 = true ∨ a 65 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 67 = true ∨ a 64 = false ∨ a 26 = false ∨ a 43 = true ∨ a 61 = true ∨ a 18 = false) := by
  intros
  grind
private theorem step3938 (a : Nat → Bool) : (a 67 = true ∨ a 64 = false ∨ a 26 = false ∨ a 43 = true ∨ a 61 = true ∨ a 18 = false) → (a 30 = true ∨ a 67 = false) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false) → (a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 43 = true ∨ a 61 = true) := by
  intros
  grind
private theorem step3939 (a : Nat → Bool) : (a 74 = true) → (a 240 = false) → (a 87 = true) → (a 39 = false) → (a 9 = false) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 6 = false ∨ a 15 = false) → (a 15 = true ∨ a 43 = false) → (a 22 = false ∨ a 6 = false ∨ a 61 = true ∨ a 18 = false ∨ a 28 = true) → (a 257 = false ∨ a 22 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 278 = false ∨ a 26 = true) → (a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 43 = true ∨ a 61 = true) → (a 64 = true ∨ a 70 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 30 = true ∨ a 67 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 26 = false ∨ a 30 = false ∨ a 18 = false ∨ a 10 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 6 = false ∨ a 61 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3940 (a : Nat → Bool) : (a 9 = false) → (a 87 = true) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false) → (a 26 = false ∨ a 30 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 40 = true ∨ a 46 = false) → (a 64 = true ∨ a 70 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 26 = false ∨ a 30 = false ∨ a 38 = true ∨ a 61 = true ∨ a 18 = false) := by
  intros
  grind
private theorem step3941 (a : Nat → Bool) : (a 5 = false) → (a 240 = false) → (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 6 = false ∨ a 61 = true ∨ a 18 = false ∨ a 28 = true) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 28 = true ∨ a 124 = false) → (a 29 = true ∨ a 67 = false) → (a 30 = true ∨ a 67 = false) → (a 26 = false ∨ a 30 = false ∨ a 38 = true ∨ a 61 = true ∨ a 18 = false) → (a 26 = true ∨ a 122 = false) → (a 278 = false ∨ a 26 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 245 = true ∨ a 122 = true ∨ a 293 = true ∨ a 30 = false ∨ a 28 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 293 = false ∨ a 21 = true) → (a 257 = false ∨ a 22 = true) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 123 = true ∨ a 122 = true ∨ a 21 = false ∨ a 29 = false ∨ a 30 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 67 = false ∨ a 61 = true ∨ a 245 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3942 (a : Nat → Bool) : (a 240 = false) → (a 26 = true ∨ a 122 = false) → (a 278 = false ∨ a 26 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 237 = false ∨ a 257 = false) → (a 257 = false ∨ a 22 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 298 = false ∨ a 30 = true) → (a 29 = false ∨ a 30 = false ∨ a 67 = true) → (a 245 = true ∨ a 122 = true ∨ a 293 = true ∨ a 30 = false ∨ a 28 = true) → (a 293 = false ∨ a 29 = true) → (a 26 = true ∨ a 67 = true ∨ a 179 = true ∨ a 246 = true ∨ a 245 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3943 (a : Nat → Bool) : (a 237 = false ∨ a 257 = false) → (a 257 = false ∨ a 22 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) := by
  intros
  grind
private theorem step3944 (a : Nat → Bool) : (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 18 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) := by
  intros
  grind
private theorem step3945 (a : Nat → Bool) : (a 57 = false) → (a 74 = true) → (a 5 = false) → (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 87 = true) → (a 9 = false) → (a 260 = false ∨ a 23 = true) → (a 245 = false ∨ a 20 = true) → (a 246 = false ∨ a 20 = true) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 57 = true ∨ a 58 = true ∨ a 61 = false) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 6 = false ∨ a 61 = true ∨ a 18 = false ∨ a 28 = true) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 179 = false ∨ a 6 = true) → (a 34 = true ∨ a 38 = false) → (a 67 = false ∨ a 61 = true ∨ a 245 = true ∨ a 18 = false ∨ a 28 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 26 = true ∨ a 67 = true ∨ a 179 = true ∨ a 246 = true ∨ a 245 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) → (a 26 = false ∨ a 30 = false ∨ a 38 = true ∨ a 61 = true ∨ a 18 = false) → (a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 43 = true ∨ a 61 = true) → (a 12 = true ∨ a 43 = false) → (a 15 = true ∨ a 43 = false) → (a 15 = false ∨ a 183 = true) → (a 183 = false ∨ a 304 = false) → (a 15 = false ∨ a 31 = false ∨ a 224 = true ∨ a 304 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 14 = false ∨ a 15 = false ∨ a 12 = false ∨ a 10 = false) → (a 40 = true ∨ a 46 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step3946 (a : Nat → Bool) : (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 20 = false ∨ a 21 = false ∨ a 245 = true ∨ a 250 = true) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 250 = false ∨ a 256 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) := by
  intros
  grind
private theorem step3947 (a : Nat → Bool) : (a 9 = false) → (a 28 = true ∨ a 124 = false) → (a 123 = true ∨ a 127 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 25 = true ∨ a 122 = false) → (a 15 = false ∨ a 14 = false ∨ a 31 = false) → (a 25 = false ∨ a 27 = false ∨ a 29 = false ∨ a 31 = false) → (a 15 = true ∨ a 43 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 127 = false ∨ a 14 = false ∨ a 45 = false ∨ a 29 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3948 (a : Nat → Bool) : (a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false) → (a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) := by
  intros
  grind
private theorem step3949 (a : Nat → Bool) : (a 9 = false) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 28 = true ∨ a 124 = false) → (a 124 = true ∨ a 128 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 15 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 13 = true ∨ a 100 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 127 = false ∨ a 14 = false ∨ a 45 = false ∨ a 29 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 28 = true) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 45 = false ∨ a 29 = false ∨ a 12 = false ∨ a 64 = false ∨ a 118 = true ∨ a 26 = false ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3950 (a : Nat → Bool) : (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false) → (a 25 = true ∨ a 122 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3951 (a : Nat → Bool) : (a 131 = true) → (a 9 = false) → (a 5 = false) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 288 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 45 = false ∨ a 29 = false ∨ a 12 = false ∨ a 64 = false ∨ a 118 = true ∨ a 26 = false ∨ a 18 = false ∨ a 28 = true) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 34 = true ∨ a 38 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 256 = false ∨ a 22 = true) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 250 = false ∨ a 21 = true) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 13 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 123 = true ∨ a 127 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 25 = true ∨ a 122 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3952 (a : Nat → Bool) : (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false) → (a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 69 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 67 = true ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3953 (a : Nat → Bool) : (a 24 = false ∨ a 64 = true) → (a 265 = false ∨ a 24 = true) → (a 27 = false ∨ a 64 = true) → (a 281 = false ∨ a 27 = true) → (a 29 = false ∨ a 30 = false ∨ a 67 = true) → (a 122 = true ∨ a 26 = false ∨ a 118 = true ∨ a 28 = true ∨ a 30 = false) → (a 292 = false ∨ a 29 = true) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 30 = false ∨ a 64 = true ∨ a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step3954 (a : Nat → Bool) : (a 217 = false ∨ a 14 = true) → (a 216 = false ∨ a 217 = false) → (a 210 = false ∨ a 214 = false) → (a 214 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 214 = false ∨ a 217 = false ∨ a 42 = false ∨ a 289 = true) := by
  intros
  grind
private theorem step3955 (a : Nat → Bool) : (a 39 = false) → (a 41 = false) → (a 5 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 15 = true ∨ a 43 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 14 = false ∨ a 12 = false ∨ a 10 = false ∨ a 6 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 15 = true ∨ a 14 = false ∨ a 10 = false ∨ a 52 = false) := by
  intros
  grind
private theorem step3956 (a : Nat → Bool) : (a 41 = false) → (a 5 = false) → (a 15 = true ∨ a 14 = false ∨ a 10 = false ∨ a 52 = false) → (a 6 = false ∨ a 15 = false) → (a 14 = false ∨ a 15 = false ∨ a 12 = false ∨ a 10 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 12 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 14 = false ∨ a 10 = false ∨ a 52 = false) := by
  intros
  grind
private theorem step3957 (a : Nat → Bool) : (a 240 = false) → (a 200 = false) → (a 27 = false ∨ a 64 = true) → (a 24 = false ∨ a 64 = true) → (a 280 = false ∨ a 27 = true) → (a 266 = false ∨ a 24 = true) → (a 30 = false ∨ a 64 = true ∨ a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 28 = true) → (a 297 = false ∨ a 30 = true) → (a 298 = false ∨ a 30 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 238 = false ∨ a 278 = false) → (a 278 = false ∨ a 279 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 199 = false ∨ a 10 = true) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 217 = false ∨ a 14 = true) → (a 14 = false ∨ a 10 = false ∨ a 52 = false) → (a 64 = true ∨ a 52 = false ∨ a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 246 = true ∨ a 179 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3958 (a : Nat → Bool) : (a 87 = true) → (a 39 = false) → (a 9 = false) → (a 5 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 69 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 67 = true ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 64 = true ∨ a 52 = false ∨ a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 246 = true ∨ a 179 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 46 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 6 = false ∨ a 15 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 246 = true ∨ a 179 = true ∨ a 20 = false ∨ a 62 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3959 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 278 = false ∨ a 384 = false ∨ a 383 = false ∨ a 360 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = true ∨ a 366 = false) → (a 245 = false ∨ a 366 = true ∨ a 369 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true) → (a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true) → (a 278 = false ∨ a 385 = true ∨ a 414 = false ∨ a 361 = true) → (a 237 = false ∨ a 361 = false ∨ a 373 = true) → (a 394 = true ∨ a 270 = false ∨ a 266 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3960 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 278 = false ∨ a 384 = false ∨ a 383 = false ∨ a 360 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = true ∨ a 366 = false) → (a 245 = false ∨ a 366 = true ∨ a 369 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 276 = false ∨ a 278 = false) → (a 237 = false ∨ a 238 = false) → (a 280 = false ∨ a 27 = true) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 394 = true ∨ a 270 = false ∨ a 266 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 413 = true ∨ a 414 = false) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 237 = false ∨ a 361 = true ∨ a 373 = false) → (a 278 = false ∨ a 385 = false ∨ a 414 = false ∨ a 361 = false) → (a 27 = true ∨ a 292 = false ∨ a 253 = false ∨ a 64 = false ∨ a 199 = true ∨ a 278 = false ∨ a 237 = false ∨ a 297 = true ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false ∨ a 287 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3961 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 278 = false ∨ a 384 = false ∨ a 383 = false ∨ a 360 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = true ∨ a 366 = false) → (a 245 = false ∨ a 366 = true ∨ a 369 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 237 = false ∨ a 361 = true ∨ a 373 = false) → (a 278 = false ∨ a 385 = false ∨ a 414 = false ∨ a 361 = false) → (a 394 = false ∨ a 271 = false ∨ a 280 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3962 (a : Nat → Bool) : (a 9 = false) → (a 87 = true) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 119 = false) → (a 414 = false ∨ a 383 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 278 = false ∨ a 384 = false ∨ a 383 = false ∨ a 360 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = true ∨ a 366 = false) → (a 245 = false ∨ a 366 = true ∨ a 369 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 275 = false ∨ a 278 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 297 = false ∨ a 30 = true) → (a 245 = false ∨ a 293 = false) → (a 287 = false ∨ a 28 = true) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 199 = false ∨ a 10 = true) → (a 40 = true ∨ a 46 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 15 = true ∨ a 43 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 15 = false ∨ a 183 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 183 = false ∨ a 304 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 15 = false ∨ a 31 = false ∨ a 224 = true ∨ a 304 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 302 = false ∨ a 31 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 272 = false ∨ a 253 = false) → (a 13 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 27 = true ∨ a 292 = false ∨ a 253 = false ∨ a 64 = false ∨ a 199 = true ∨ a 278 = false ∨ a 237 = false ∨ a 297 = true ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false ∨ a 287 = true ∨ a 413 = true ∨ a 414 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 394 = false ∨ a 271 = false ∨ a 280 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 413 = true ∨ a 414 = false) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true) → (a 278 = false ∨ a 385 = true ∨ a 414 = false ∨ a 361 = true) → (a 237 = false ∨ a 361 = false ∨ a 373 = true) → (a 10 = true ∨ a 278 = false ∨ a 38 = true ∨ a 237 = false ∨ a 256 = false ∨ a 30 = true ∨ a 245 = false ∨ a 21 = false ∨ a 65 = true ∨ a 26 = false ∨ a 67 = true ∨ a 62 = true ∨ a 28 = true ∨ a 413 = true ∨ a 414 = false ∨ a 224 = true) := by
  intros
  grind
private theorem step3965 (a : Nat → Bool) : (a 113 = false) → (a 240 = false) → (a 288 = false ∨ a 28 = true) → (a 29 = true ∨ a 67 = false) → (a 30 = true ∨ a 67 = false) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 30 = false) → (a 22 = true ∨ a 116 = false) → (a 256 = false ∨ a 22 = true) → (a 257 = false ∨ a 22 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 250 = false ∨ a 253 = false) → (a 250 = false ∨ a 21 = true) → (a 278 = false ∨ a 26 = true) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false) → (a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false) → (a 122 = true ∨ a 26 = false ∨ a 118 = true ∨ a 28 = true ∨ a 30 = false) → (a 292 = false ∨ a 293 = false) → (a 281 = false ∨ a 27 = true) → (a 265 = false ∨ a 24 = true) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 67 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3966 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 238 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 238 = false ∨ a 360 = true ∨ a 384 = false) → (a 257 = false ∨ a 372 = true ∨ a 371 = true ∨ a 360 = false) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 246 = false ∨ a 365 = false ∨ a 371 = true) → (a 250 = false ∨ a 368 = true ∨ a 365 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = false ∨ a 366 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 293 = false ∨ a 394 = true ∨ a 370 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 250 = false ∨ a 370 = true ∨ a 411 = true ∨ a 367 = false) → (a 265 = false ∨ a 379 = false ∨ a 382 = true) → (a 246 = false ∨ a 367 = true ∨ a 373 = false) → (a 276 = false ∨ a 385 = true ∨ a 414 = false ∨ a 379 = true) → (a 257 = false ∨ a 373 = true ∨ a 412 = true ∨ a 361 = false) → (a 238 = false ∨ a 361 = true ∨ a 385 = false) → (a 394 = true ∨ a 276 = false ∨ a 265 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3967 (a : Nat → Bool) : (a 270 = false ∨ a 272 = false) → (a 414 = false ∨ a 383 = true) → (a 238 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 238 = false ∨ a 360 = true ∨ a 384 = false) → (a 257 = false ∨ a 372 = true ∨ a 371 = true ∨ a 360 = false) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 246 = false ∨ a 365 = false ∨ a 371 = true) → (a 250 = false ∨ a 368 = true ∨ a 365 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = false ∨ a 366 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 265 = false ∨ a 24 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 394 = true ∨ a 276 = false ∨ a 265 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 413 = true ∨ a 414 = false) → (a 293 = false ∨ a 394 = false ∨ a 370 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 250 = false ∨ a 370 = false ∨ a 411 = true ∨ a 367 = true) → (a 265 = false ∨ a 379 = true ∨ a 382 = false) → (a 246 = false ∨ a 367 = false ∨ a 373 = true) → (a 276 = false ∨ a 385 = false ∨ a 414 = false ∨ a 379 = false) → (a 257 = false ∨ a 373 = false ∨ a 412 = true ∨ a 361 = true) → (a 238 = false ∨ a 361 = false ∨ a 385 = true) → (a 265 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 287 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3968 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 238 = false ∨ a 371 = false ∨ a 383 = false) → (a 414 = false ∨ a 384 = true) → (a 238 = false ∨ a 360 = true ∨ a 384 = false) → (a 257 = false ∨ a 372 = true ∨ a 371 = true ∨ a 360 = false) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 246 = false ∨ a 365 = false ∨ a 371 = true) → (a 250 = false ∨ a 368 = true ∨ a 365 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = false ∨ a 366 = false) → (a 411 = false ∨ a 369 = true) → (a 412 = false ∨ a 371 = true) → (a 293 = false ∨ a 394 = false ∨ a 370 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 250 = false ∨ a 370 = false ∨ a 411 = true ∨ a 367 = true) → (a 281 = false ∨ a 388 = true ∨ a 382 = false) → (a 246 = false ∨ a 367 = false ∨ a 373 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = false ∨ a 388 = false) → (a 257 = false ∨ a 373 = false ∨ a 412 = true ∨ a 361 = true) → (a 238 = false ∨ a 361 = false ∨ a 385 = true) → (a 394 = false ∨ a 275 = false ∨ a 281 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3973 (a : Nat → Bool) : (a 113 = false) → (a 240 = false) → (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 22 = true ∨ a 116 = false) → (a 257 = false ∨ a 22 = true) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 278 = false ∨ a 26 = true) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 29 = true ∨ a 67 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false) → (a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 22 = true ∨ a 69 = false ∨ a 127 = true ∨ a 18 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3975 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 279 = false ∨ a 383 = false ∨ a 335 = false) → (a 197 = false ∨ a 335 = true ∨ a 347 = false) → (a 414 = false ∨ a 384 = true) → (a 279 = false ∨ a 384 = false ∨ a 383 = false ∨ a 336 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 216 = false ∨ a 348 = true ∨ a 347 = true ∨ a 342 = false) → (a 205 = false ∨ a 342 = true ∨ a 345 = false) → (a 407 = false ∨ a 345 = true) → (a 408 = false ∨ a 347 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 279 = false ∨ a 385 = true ∨ a 414 = false ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 394 = true ∨ a 205 = false ∨ a 214 = false ∨ a 292 = false ∨ a 216 = false ∨ a 270 = false ∨ a 266 = false ∨ a 197 = false ∨ a 279 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3976 (a : Nat → Bool) : (a 200 = false) → (a 414 = false ∨ a 384 = true) → (a 414 = false ∨ a 383 = true) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 199 = false ∨ a 279 = false) → (a 276 = false ∨ a 279 = false) → (a 279 = false ∨ a 383 = false ∨ a 335 = false) → (a 279 = false ∨ a 384 = false ∨ a 383 = false ∨ a 336 = false) → (a 206 = false ∨ a 197 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 197 = false ∨ a 335 = true ∨ a 347 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true) → (a 265 = false ∨ a 266 = false) → (a 270 = false ∨ a 272 = false) → (a 408 = false ∨ a 347 = true) → (a 216 = false ∨ a 348 = true ∨ a 347 = true ∨ a 342 = false) → (a 210 = false ∨ a 216 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 12 = false ∨ a 13 = false ∨ a 205 = true ∨ a 210 = true) → (a 205 = false ∨ a 342 = true ∨ a 345 = false) → (a 407 = false ∨ a 345 = true) → (a 394 = true ∨ a 205 = false ∨ a 214 = false ∨ a 292 = false ∨ a 216 = false ∨ a 270 = false ∨ a 266 = false ∨ a 197 = false ∨ a 279 = false ∨ a 413 = true ∨ a 414 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 279 = false ∨ a 385 = false ∨ a 414 = false ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 217 = true ∨ a 24 = false ∨ a 281 = true ∨ a 280 = true ∨ a 10 = false ∨ a 12 = false ∨ a 29 = false ∨ a 297 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 238 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3977 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 206 = false ∨ a 341 = false ∨ a 347 = true) → (a 210 = false ∨ a 344 = true ∨ a 341 = true) → (a 414 = false ∨ a 384 = true) → (a 199 = false ∨ a 336 = true ∨ a 384 = false) → (a 217 = false ∨ a 348 = true ∨ a 347 = true ∨ a 336 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 210 = false ∨ a 345 = false ∨ a 344 = false ∨ a 342 = false) → (a 407 = false ∨ a 345 = true) → (a 408 = false ∨ a 347 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 294 = false ∨ a 394 = false ∨ a 346 = true) → (a 265 = false ∨ a 379 = true ∨ a 382 = false) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 276 = false ∨ a 385 = false ∨ a 414 = false ∨ a 379 = false) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 199 = false ∨ a 337 = false ∨ a 385 = true) → (a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true) → (a 394 = false ∨ a 265 = false ∨ a 276 = false ∨ a 272 = false ∨ a 294 = false ∨ a 210 = false ∨ a 206 = false ∨ a 199 = false ∨ a 217 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3978 (a : Nat → Bool) : (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 220 = false ∨ a 15 = true) → (a 414 = false ∨ a 384 = true) → (a 414 = false ∨ a 383 = true) → (a 280 = false ∨ a 27 = true) → (a 281 = false ∨ a 27 = true) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 217 = true ∨ a 24 = false ∨ a 281 = true ∨ a 280 = true ∨ a 10 = false ∨ a 12 = false ∨ a 29 = false ∨ a 297 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 238 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) → (a 217 = false ∨ a 279 = false) → (a 197 = false ∨ a 217 = false) → (a 216 = false ∨ a 217 = false) → (a 214 = false ∨ a 217 = false ∨ a 42 = false ∨ a 289 = true) → (a 10 = false ∨ a 26 = false ∨ a 199 = true ∨ a 279 = true) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 13 = false ∨ a 29 = false ∨ a 214 = true ∨ a 294 = true) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 266 = false ∨ a 199 = false) → (a 199 = false ∨ a 336 = true ∨ a 384 = false) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 206 = false ∨ a 341 = false ∨ a 347 = true) → (a 292 = false ∨ a 294 = false) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 408 = false ∨ a 347 = true) → (a 217 = false ∨ a 348 = true ∨ a 347 = true ∨ a 336 = false) → (a 210 = false ∨ a 344 = true ∨ a 341 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 210 = false ∨ a 345 = false ∨ a 344 = false ∨ a 342 = false) → (a 407 = false ∨ a 345 = true) → (a 394 = false ∨ a 265 = false ∨ a 276 = false ∨ a 272 = false ∨ a 294 = false ∨ a 210 = false ∨ a 206 = false ∨ a 199 = false ∨ a 217 = false ∨ a 413 = true ∨ a 414 = false) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false) → (a 265 = false ∨ a 379 = false ∨ a 382 = true) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 276 = false ∨ a 385 = true ∨ a 414 = false ∨ a 379 = true) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 199 = false ∨ a 337 = true ∨ a 385 = false) → (a 27 = true ∨ a 10 = false ∨ a 42 = false ∨ a 29 = false ∨ a 64 = false ∨ a 178 = true ∨ a 299 = true ∨ a 297 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3979 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 206 = false ∨ a 341 = false ∨ a 347 = true) → (a 210 = false ∨ a 344 = true ∨ a 341 = true) → (a 414 = false ∨ a 384 = true) → (a 199 = false ∨ a 336 = true ∨ a 384 = false) → (a 217 = false ∨ a 348 = true ∨ a 347 = true ∨ a 336 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 210 = false ∨ a 345 = false ∨ a 344 = false ∨ a 342 = false) → (a 407 = false ∨ a 345 = true) → (a 408 = false ∨ a 347 = true) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 275 = false ∨ a 385 = true ∨ a 414 = false ∨ a 388 = true) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 199 = false ∨ a 337 = true ∨ a 385 = false) → (a 394 = true ∨ a 281 = false ∨ a 275 = false ∨ a 272 = false ∨ a 294 = false ∨ a 210 = false ∨ a 206 = false ∨ a 199 = false ∨ a 217 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3980 (a : Nat → Bool) : (a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 27 = false) → (a 265 = false ∨ a 24 = true) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 220 = false ∨ a 15 = true) → (a 414 = false ∨ a 384 = true) → (a 414 = false ∨ a 383 = true) → (a 217 = false ∨ a 279 = false) → (a 197 = false ∨ a 217 = false) → (a 216 = false ∨ a 217 = false) → (a 214 = false ∨ a 217 = false ∨ a 42 = false ∨ a 289 = true) → (a 10 = false ∨ a 26 = false ∨ a 199 = true ∨ a 279 = true) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 13 = false ∨ a 29 = false ∨ a 214 = true ∨ a 294 = true) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 280 = false ∨ a 199 = false) → (a 199 = false ∨ a 336 = true ∨ a 384 = false) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 206 = false ∨ a 341 = false ∨ a 347 = true) → (a 292 = false ∨ a 294 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 408 = false ∨ a 347 = true) → (a 217 = false ∨ a 348 = true ∨ a 347 = true ∨ a 336 = false) → (a 210 = false ∨ a 344 = true ∨ a 341 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 210 = false ∨ a 345 = false ∨ a 344 = false ∨ a 342 = false) → (a 407 = false ∨ a 345 = true) → (a 394 = true ∨ a 281 = false ∨ a 275 = false ∨ a 272 = false ∨ a 294 = false ∨ a 210 = false ∨ a 206 = false ∨ a 199 = false ∨ a 217 = false ∨ a 413 = true ∨ a 414 = false) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 294 = false ∨ a 394 = false ∨ a 346 = true) → (a 281 = false ∨ a 388 = true ∨ a 382 = false) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = false ∨ a 388 = false) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 199 = false ∨ a 337 = false ∨ a 385 = true) → (a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true) → (a 217 = false ∨ a 27 = false ∨ a 10 = false ∨ a 42 = false ∨ a 29 = false ∨ a 178 = true ∨ a 299 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 289 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3981 (a : Nat → Bool) : (a 414 = false ∨ a 383 = true) → (a 279 = false ∨ a 383 = false ∨ a 335 = false) → (a 197 = false ∨ a 335 = true ∨ a 347 = false) → (a 414 = false ∨ a 384 = true) → (a 279 = false ∨ a 384 = false ∨ a 383 = false ∨ a 336 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 216 = false ∨ a 348 = true ∨ a 347 = true ∨ a 342 = false) → (a 205 = false ∨ a 342 = true ∨ a 345 = false) → (a 407 = false ∨ a 345 = true) → (a 408 = false ∨ a 347 = true) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 279 = false ∨ a 385 = false ∨ a 414 = false ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 394 = false ∨ a 205 = false ∨ a 214 = false ∨ a 292 = false ∨ a 216 = false ∨ a 271 = false ∨ a 280 = false ∨ a 197 = false ∨ a 279 = false ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3982 (a : Nat → Bool) : (a 87 = true) → (a 41 = false) → (a 9 = false) → (a 200 = false) → (a 30 = true ∨ a 67 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 299 = false ∨ a 30 = true) → (a 297 = false ∨ a 30 = true) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 414 = false ∨ a 384 = true) → (a 414 = false ∨ a 383 = true) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 27 = true ∨ a 10 = false ∨ a 42 = false ∨ a 29 = false ∨ a 64 = false ∨ a 178 = true ∨ a 299 = true ∨ a 297 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) → (a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 27 = false) → (a 265 = false ∨ a 24 = true) → (a 266 = false ∨ a 24 = true) → (a 217 = false ∨ a 27 = false ∨ a 10 = false ∨ a 42 = false ∨ a 29 = false ∨ a 178 = true ∨ a 299 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 301 = true ∨ a 253 = true ∨ a 289 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 199 = false ∨ a 279 = false) → (a 275 = false ∨ a 279 = false) → (a 279 = false ∨ a 383 = false ∨ a 335 = false) → (a 279 = false ∨ a 384 = false ∨ a 383 = false ∨ a 336 = false) → (a 206 = false ∨ a 197 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 197 = false ∨ a 335 = true ∨ a 347 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true) → (a 280 = false ∨ a 281 = false) → (a 271 = false ∨ a 272 = false) → (a 408 = false ∨ a 347 = true) → (a 216 = false ∨ a 348 = true ∨ a 347 = true ∨ a 342 = false) → (a 210 = false ∨ a 216 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 12 = false ∨ a 13 = false ∨ a 205 = true ∨ a 210 = true) → (a 205 = false ∨ a 342 = true ∨ a 345 = false) → (a 407 = false ∨ a 345 = true) → (a 394 = false ∨ a 205 = false ∨ a 214 = false ∨ a 292 = false ∨ a 216 = false ∨ a 271 = false ∨ a 280 = false ∨ a 197 = false ∨ a 279 = false ∨ a 413 = true ∨ a 414 = false) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 279 = false ∨ a 385 = true ∨ a 414 = false ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 65 = true ∨ a 38 = true ∨ a 178 = true ∨ a 30 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 302 = true ∨ a 301 = true ∨ a 253 = true ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3983 (a : Nat → Bool) : (a 65 = true ∨ a 38 = true ∨ a 178 = true ∨ a 30 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 302 = true ∨ a 301 = true ∨ a 253 = true ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 27 = false) → (a 38 = true ∨ a 178 = true ∨ a 414 = false ∨ a 30 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 302 = true ∨ a 301 = true ∨ a 253 = true ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true) := by
  intros
  grind
private theorem step3984 (a : Nat → Bool) : (a 113 = false) → (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 5 = false) → (a 21 = true ∨ a 116 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 253 = false ∨ a 21 = true) → (a 31 = false ∨ a 123 = true) → (a 123 = true ∨ a 127 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 301 = false ∨ a 31 = true) → (a 302 = false ∨ a 31 = true) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 25 = true ∨ a 122 = false) → (a 26 = true ∨ a 122 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 178 = false ∨ a 6 = true) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 178 = true ∨ a 414 = false ∨ a 30 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 302 = true ∨ a 301 = true ∨ a 253 = true ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true) → (a 123 = true ∨ a 21 = true ∨ a 22 = false ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3985 (a : Nat → Bool) : (a 246 = false ∨ a 20 = true) → (a 246 = false ∨ a 256 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 246 = false ∨ a 250 = true ∨ a 288 = true) := by
  intros
  grind
private theorem step3986 (a : Nat → Bool) : (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 260 = false ∨ a 23 = true) → (a 124 = true ∨ a 128 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 298 = false ∨ a 30 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 179 = false ∨ a 6 = true) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 14 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 25 = true ∨ a 122 = false) → (a 27 = false ∨ a 26 = false ∨ a 25 = false ∨ a 31 = false) → (a 27 = true ∨ a 65 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 13 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 26 = false ∨ a 246 = true ∨ a 31 = false ∨ a 118 = true ∨ a 22 = false ∨ a 69 = false ∨ a 237 = true ∨ a 124 = true) := by
  intros
  grind
private theorem step3987 (a : Nat → Bool) : (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 289 = false ∨ a 28 = true) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 285 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 21 = true ∨ a 116 = false) → (a 245 = false ∨ a 21 = true) → (a 250 = false ∨ a 21 = true) → (a 293 = false ∨ a 21 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 123 = true ∨ a 21 = true ∨ a 22 = false ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true ∨ a 414 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 260 = false ∨ a 23 = true) → (a 246 = false ∨ a 250 = true ∨ a 288 = true) → (a 26 = false ∨ a 246 = true ∨ a 31 = false ∨ a 118 = true ∨ a 22 = false ∨ a 69 = false ∨ a 237 = true ∨ a 124 = true) → (a 26 = true ∨ a 122 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 245 = true ∨ a 122 = true ∨ a 293 = true ∨ a 30 = false ∨ a 28 = true) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 298 = false ∨ a 30 = true) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 179 = false ∨ a 6 = true) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 14 = true ∨ a 100 = false) → (a 21 = true ∨ a 22 = false ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 237 = true ∨ a 28 = true ∨ a 413 = true ∨ a 414 = false) := by
  intros
  grind
private theorem step3988 (a : Nat → Bool) : (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 119 = false) → (a 200 = false) → (a 9 = false) → (a 39 = false) → (a 87 = true) → (a 28 = true ∨ a 124 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 14 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 217 = false ∨ a 14 = true) → (a 6 = false ∨ a 15 = false) → (a 15 = true ∨ a 43 = false) → (a 21 = false ∨ a 22 = false ∨ a 116 = true) → (a 26 = true ∨ a 122 = false) → (a 279 = false ∨ a 26 = true) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 293 = false ∨ a 29 = true) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 245 = false ∨ a 20 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 22 = false ∨ a 20 = false ∨ a 30 = false ∨ a 6 = false) → (a 66 = true ∨ a 70 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 26 = true ∨ a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3992 (a : Nat → Bool) : (a 205 = false ∨ a 12 = true) → (a 205 = false ∨ a 210 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) := by
  intros
  grind
private theorem step3993 (a : Nat → Bool) : (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 294 = false ∨ a 29 = true) → (a 13 = false ∨ a 205 = true ∨ a 126 = false ∨ a 221 = true ∨ a 21 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3994 (a : Nat → Bool) : (a 97 = false) → (a 95 = false) → (a 41 = false) → (a 143 = true) → (a 39 = false) → (a 119 = false) → (a 87 = true) → (a 289 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 6 = false ∨ a 15 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 221 = false ∨ a 15 = true) → (a 14 = true ∨ a 100 = false) → (a 216 = false ∨ a 14 = true) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 26 = true ∨ a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 13 = false ∨ a 205 = true ∨ a 126 = false ∨ a 221 = true ∨ a 21 = false ∨ a 28 = true) → (a 210 = false ∨ a 13 = true) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 123 = true ∨ a 127 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 25 = true ∨ a 122 = false) → (a 66 = true ∨ a 70 = false) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3995 (a : Nat → Bool) : (a 87 = true) → (a 9 = false) → (a 41 = false) → (a 200 = false) → (a 12 = true ∨ a 43 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 67 = true ∨ a 71 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 61 = true ∨ a 71 = true ∨ a 76 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 30 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 26 = true ∨ a 122 = false) → (a 279 = false ∨ a 26 = true) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 217 = false ∨ a 14 = true) → (a 14 = false ∨ a 15 = false ∨ a 30 = false ∨ a 31 = false) → (a 67 = true ∨ a 12 = true ∨ a 126 = false ∨ a 30 = false ∨ a 38 = true ∨ a 61 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step3996 (a : Nat → Bool) : (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 13 = true ∨ a 100 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 123 = true ∨ a 127 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 26 = true ∨ a 122 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 123 = true ∨ a 13 = true ∨ a 30 = false ∨ a 22 = false) := by
  intros
  grind
private theorem step3997 (a : Nat → Bool) : (a 5 = false) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 119 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 289 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 13 = true ∨ a 100 = false) → (a 210 = false ∨ a 13 = true) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 123 = true ∨ a 13 = true ∨ a 30 = false ∨ a 22 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 216 = false ∨ a 14 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 29 = true ∨ a 67 = false) → (a 67 = true ∨ a 12 = true ∨ a 126 = false ∨ a 30 = false ∨ a 38 = true ∨ a 61 = true ∨ a 28 = true) → (a 13 = true ∨ a 30 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3998 (a : Nat → Bool) : (a 144 = false) → (a 200 = false) → (a 9 = false) → (a 87 = true) → (a 289 = false ∨ a 28 = true) → (a 286 = false ∨ a 28 = true) → (a 118 = false ∨ a 126 = false ∨ a 132 = true) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 108 = false ∨ a 132 = false ∨ a 144 = true) → (a 29 = true ∨ a 67 = false) → (a 102 = false ∨ a 108 = true) → (a 100 = false ∨ a 102 = true) → (a 13 = false ∨ a 14 = false ∨ a 100 = true) → (a 216 = false ∨ a 14 = true) → (a 217 = false ∨ a 14 = true) → (a 219 = false ∨ a 14 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 13 = false ∨ a 205 = true ∨ a 126 = false ∨ a 221 = true ∨ a 21 = false ∨ a 28 = true) → (a 221 = false ∨ a 15 = true) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 300 = false ∨ a 31 = true) → (a 30 = false ∨ a 300 = true ∨ a 286 = true ∨ a 277 = true ∨ a 258 = true ∨ a 219 = true) → (a 277 = false ∨ a 279 = false) → (a 277 = false ∨ a 26 = true) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 30 = false) → (a 126 = false ∨ a 13 = false ∨ a 30 = false ∨ a 258 = true ∨ a 38 = true ∨ a 61 = true ∨ a 118 = false ∨ a 21 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step3999 (a : Nat → Bool) : (a 5 = false) → (a 119 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 21 = false ∨ a 22 = false ∨ a 116 = true) → (a 116 = false ∨ a 118 = true) → (a 289 = false ∨ a 28 = true) → (a 258 = false ∨ a 298 = false) → (a 298 = false ∨ a 299 = false) → (a 298 = false ∨ a 30 = true) → (a 13 = true ∨ a 30 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 126 = false ∨ a 13 = false ∨ a 30 = false ∨ a 258 = true ∨ a 38 = true ∨ a 61 = true ∨ a 118 = false ∨ a 21 = false ∨ a 28 = true) → (a 122 = false ∨ a 126 = true) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 14 = false ∨ a 30 = false ∨ a 219 = true ∨ a 299 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 266 = false ∨ a 26 = true) → (a 280 = false ∨ a 26 = true) → (a 221 = false ∨ a 15 = true) → (a 216 = false ∨ a 219 = false) → (a 122 = true ∨ a 123 = true ∨ a 116 = false ∨ a 22 = false ∨ a 29 = false ∨ a 280 = true ∨ a 266 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 294 = false ∨ a 29 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 298 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4000 (a : Nat → Bool) : (a 41 = false) → (a 87 = true) → (a 200 = false) → (a 289 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 270 = false ∨ a 25 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 15 = true ∨ a 43 = false) → (a 220 = false ∨ a 15 = true) → (a 221 = false ∨ a 15 = true) → (a 123 = true ∨ a 25 = true ∨ a 30 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 30 = true ∨ a 67 = false) → (a 299 = false ∨ a 30 = true) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 205 = false ∨ a 206 = false) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 216 = false ∨ a 217 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 197 = false ∨ a 10 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 24 = true ∨ a 65 = false) → (a 276 = false ∨ a 279 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 100 = false ∨ a 29 = false ∨ a 294 = true ∨ a 38 = true ∨ a 178 = true ∨ a 61 = true ∨ a 21 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4002 (a : Nat → Bool) : (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 25 = false ∨ a 24 = false ∨ a 27 = false ∨ a 29 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) := by
  intros
  grind
private theorem step4003 (a : Nat → Bool) : (a 9 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 14 = false ∨ a 10 = false ∨ a 52 = false) → (a 40 = true ∨ a 46 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 52 = false ∨ a 14 = false ∨ a 38 = true) := by
  intros
  grind
private theorem step4006 (a : Nat → Bool) : (a 131 = true) → (a 97 = false) → (a 95 = false) → (a 143 = true) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 13 = true ∨ a 100 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 123 = true ∨ a 127 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 21 = false ∨ a 25 = false ∨ a 29 = false ∨ a 118 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4007 (a : Nat → Bool) : (a 113 = false) → (a 131 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 22 = true ∨ a 116 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 28 = true ∨ a 124 = false) → (a 124 = true ∨ a 128 = false) → (a 21 = false ∨ a 25 = false ∨ a 29 = false ∨ a 118 = true ∨ a 28 = true) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 123 = true ∨ a 127 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 13 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 25 = false ∨ a 29 = false ∨ a 22 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4009 (a : Nat → Bool) : (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 14 = false) → (a 216 = false ∨ a 14 = true) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 221 = false ∨ a 15 = true) → (a 31 = false ∨ a 30 = false ∨ a 26 = false ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) := by
  intros
  grind
private theorem step4010 (a : Nat → Bool) : (a 87 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 9 = false) → (a 5 = false) → (a 294 = false ∨ a 29 = true) → (a 29 = true ∨ a 67 = false) → (a 28 = true ∨ a 124 = false) → (a 124 = true ∨ a 128 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 289 = false ∨ a 28 = true) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 31 = false ∨ a 30 = false ∨ a 26 = false ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 10 = false ∨ a 14 = false ∨ a 26 = false ∨ a 30 = false) → (a 15 = true ∨ a 43 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 14 = false ∨ a 12 = false ∨ a 6 = false ∨ a 30 = false) → (a 34 = true ∨ a 38 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 65 = true ∨ a 26 = false ∨ a 29 = true ∨ a 118 = true ∨ a 69 = false ∨ a 62 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4012 (a : Nat → Bool) : (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 27 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) := by
  intros
  grind
private theorem step4013 (a : Nat → Bool) : (a 56 = true ∨ a 62 = false) → (a 69 = true ∨ a 56 = true) → (a 65 = true ∨ a 26 = false ∨ a 29 = true ∨ a 118 = true ∨ a 69 = false ∨ a 62 = true ∨ a 28 = true) → (a 56 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) := by
  intros
  grind
private theorem step4014 (a : Nat → Bool) : (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 17 = false) → (a 56 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 28 = true ∨ a 124 = false) → (a 124 = true ∨ a 128 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 289 = false ∨ a 28 = true) → (a 294 = false ∨ a 29 = true) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 22 = true ∨ a 69 = false ∨ a 127 = true ∨ a 18 = false ∨ a 28 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 123 = true ∨ a 127 = false) → (a 31 = false ∨ a 30 = false ∨ a 26 = false ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 69 = false ∨ a 22 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) := by
  intros
  grind
private theorem step4015 (a : Nat → Bool) : (a 131 = true) → (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 200 = false) → (a 9 = false) → (a 39 = false) → (a 87 = true) → (a 57 = false) → (a 258 = false ∨ a 22 = true) → (a 289 = false ∨ a 28 = true) → (a 286 = false ∨ a 28 = true) → (a 300 = false ∨ a 31 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 220 = false ∨ a 15 = true) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 126 = false ∨ a 221 = true ∨ a 21 = false ∨ a 28 = true) → (a 205 = false ∨ a 206 = false) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 217 = false) → (a 216 = false ∨ a 219 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 30 = false ∨ a 300 = true ∨ a 286 = true ∨ a 277 = true ∨ a 258 = true ∨ a 219 = true) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 197 = false ∨ a 10 = true) → (a 299 = false ∨ a 30 = true) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 178 = false ∨ a 6 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 6 = false ∨ a 23 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 23 = true ∨ a 59 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 31 = true ∨ a 69 = true ∨ a 279 = true ∨ a 277 = true ∨ a 22 = true ∨ a 118 = true ∨ a 126 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4016 (a : Nat → Bool) : (a 17 = false) → (a 240 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 56 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 122 = false ∨ a 126 = true) → (a 292 = false ∨ a 29 = true) → (a 257 = false ∨ a 22 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 276 = false ∨ a 278 = false) → (a 277 = false ∨ a 278 = false) → (a 278 = false ∨ a 279 = false) → (a 69 = false ∨ a 22 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 31 = true ∨ a 69 = true ∨ a 279 = true ∨ a 277 = true ∨ a 22 = true ∨ a 118 = true ∨ a 126 = false ∨ a 28 = true) → (a 27 = false ∨ a 26 = false ∨ a 25 = false ∨ a 31 = false) → (a 281 = false ∨ a 27 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 265 = false ∨ a 266 = false) → (a 265 = false ∨ a 24 = true) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 22 = true ∨ a 118 = true ∨ a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) := by
  intros
  grind
private theorem step4017 (a : Nat → Bool) : (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 27 = false ∨ a 26 = false ∨ a 25 = false ∨ a 31 = false) → (a 263 = false ∨ a 23 = true) → (a 282 = false ∨ a 27 = true) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 31 = false ∨ a 295 = true ∨ a 22 = false ∨ a 25 = false ∨ a 26 = false ∨ a 291 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step4018 (a : Nat → Bool) : (a 17 = false) → (a 68 = true) → (a 63 = false) → (a 9 = false) → (a 87 = true) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 5 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 291 = false ∨ a 29 = true) → (a 56 = true ∨ a 118 = true ∨ a 65 = true ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 22 = true ∨ a 118 = true ∨ a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 295 = false ∨ a 30 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 64 = true ∨ a 66 = true ∨ a 68 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 63 = true ∨ a 69 = true ∨ a 76 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 31 = false ∨ a 295 = true ∨ a 22 = false ∨ a 25 = false ∨ a 26 = false ∨ a 291 = true ∨ a 224 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 118 = true ∨ a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step4019 (a : Nat → Bool) : (a 68 = true) → (a 17 = false) → (a 87 = true) → (a 5 = false) → (a 9 = false) → (a 64 = true ∨ a 66 = true ∨ a 68 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 69 = true ∨ a 56 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 34 = true ∨ a 38 = false) → (a 40 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 66 = true ∨ a 62 = true ∨ a 20 = false ∨ a 22 = false ∨ a 65 = true ∨ a 26 = false) := by
  intros
  grind
private theorem step4020 (a : Nat → Bool) : (a 113 = false) → (a 57 = false) → (a 17 = false) → (a 288 = false ∨ a 28 = true) → (a 293 = false ∨ a 29 = true) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 118 = true ∨ a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 245 = false ∨ a 20 = true) → (a 245 = false ∨ a 250 = false) → (a 23 = true ∨ a 59 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 256 = false ∨ a 258 = false) → (a 66 = true ∨ a 62 = true ∨ a 20 = false ∨ a 22 = false ∨ a 65 = true ∨ a 26 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 30 = false) → (a 22 = false ∨ a 30 = false ∨ a 258 = true ∨ a 298 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 298 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step4021 (a : Nat → Bool) : (a 123 = true ∨ a 25 = true ∨ a 30 = false) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 30 = false ∨ a 25 = true ∨ a 22 = false ∨ a 26 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4022 (a : Nat → Bool) : (a 131 = true) → (a 119 = false) → (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 57 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 245 = false ∨ a 246 = false) → (a 245 = false ∨ a 20 = true) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 23 = true ∨ a 59 = false) → (a 260 = false ∨ a 23 = true) → (a 14 = true ∨ a 100 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 66 = true ∨ a 62 = true ∨ a 20 = false ∨ a 22 = false ∨ a 65 = true ∨ a 26 = false) → (a 179 = false ∨ a 6 = true) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 237 = false ∨ a 18 = true) → (a 126 = true ∨ a 66 = true ∨ a 298 = true ∨ a 22 = false ∨ a 26 = false ∨ a 293 = true) := by
  intros
  grind
private theorem step4023 (a : Nat → Bool) : (a 74 = true) → (a 57 = false) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 293 = false ∨ a 29 = true) → (a 291 = false ∨ a 29 = true) → (a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 22 = true ∨ a 28 = true ∨ a 122 = true ∨ a 293 = true) → (a 25 = false ∨ a 26 = false ∨ a 122 = true) → (a 270 = false ∨ a 25 = true) → (a 30 = false ∨ a 25 = true ∨ a 22 = false ∨ a 26 = false ∨ a 28 = true) → (a 298 = false ∨ a 30 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 126 = true ∨ a 66 = true ∨ a 298 = true ∨ a 22 = false ∨ a 26 = false ∨ a 293 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 31 = false ∨ a 22 = false ∨ a 127 = true ∨ a 288 = true ∨ a 282 = true ∨ a 293 = true ∨ a 291 = true ∨ a 224 = true) → (a 23 = true ∨ a 59 = false) → (a 280 = false ∨ a 282 = false) → (a 282 = false ∨ a 27 = true) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 276 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 24 = true ∨ a 65 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 66 = true ∨ a 62 = true ∨ a 20 = false ∨ a 22 = false ∨ a 65 = true ∨ a 26 = false) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 57 = true ∨ a 58 = true ∨ a 61 = false) → (a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step4024 (a : Nat → Bool) : (a 281 = false ∨ a 282 = false) → (a 282 = false ∨ a 27 = true) → (a 282 = false ∨ a 302 = false) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 270 = false ∨ a 271 = false) → (a 271 = false ∨ a 25 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 265 = false ∨ a 24 = true) → (a 282 = false ∨ a 276 = true ∨ a 275 = true ∨ a 287 = true ∨ a 292 = true) := by
  intros
  grind
private theorem step4025 (a : Nat → Bool) : (a 131 = true) → (a 119 = false) → (a 113 = false) → (a 143 = true) → (a 95 = false) → (a 97 = false) → (a 240 = false) → (a 17 = false) → (a 293 = false ∨ a 29 = true) → (a 292 = false ∨ a 29 = true) → (a 291 = false ∨ a 29 = true) → (a 28 = true ∨ a 124 = false) → (a 287 = false ∨ a 28 = true) → (a 288 = false ∨ a 28 = true) → (a 26 = false ∨ a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 26 = true ∨ a 122 = false) → (a 275 = false ∨ a 26 = true) → (a 276 = false ∨ a 26 = true) → (a 278 = false ∨ a 26 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 22 = true ∨ a 28 = true ∨ a 122 = true ∨ a 293 = true) → (a 282 = false ∨ a 276 = true ∨ a 275 = true ∨ a 287 = true ∨ a 292 = true) → (a 31 = false ∨ a 22 = false ∨ a 127 = true ∨ a 288 = true ∨ a 282 = true ∨ a 293 = true ∨ a 291 = true ∨ a 224 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 245 = false ∨ a 246 = false) → (a 245 = false ∨ a 20 = true) → (a 245 = false ∨ a 250 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 23 = true ∨ a 59 = false) → (a 260 = false ∨ a 23 = true) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 14 = true ∨ a 100 = false) → (a 256 = false ∨ a 257 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 179 = false ∨ a 6 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 237 = false ∨ a 18 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 298 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) := by
  intros
  grind
private theorem step4037 (a : Nat → Bool) : (a 240 = false) → (a 17 = false) → (a 200 = false) → (a 87 = true) → (a 280 = false ∨ a 282 = false) → (a 282 = false ∨ a 27 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 276 = false) → (a 275 = false ∨ a 278 = false) → (a 275 = false ∨ a 279 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 24 = true ∨ a 65 = false) → (a 266 = false ∨ a 24 = true) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 238 = false ∨ a 18 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 199 = false ∨ a 10 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 217 = false ∨ a 14 = true) → (a 14 = false ∨ a 10 = false ∨ a 52 = false) → (a 282 = false ∨ a 270 = true ∨ a 297 = true ∨ a 67 = true ∨ a 26 = false ∨ a 287 = true ∨ a 59 = true ∨ a 257 = true) := by
  intros
  grind
private theorem step4039 (a : Nat → Bool) : (a 216 = false ∨ a 14 = true) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) := by
  intros
  grind
private theorem step4040 (a : Nat → Bool) : (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 116 = false ∨ a 293 = true ∨ a 298 = true ∨ a 237 = true ∨ a 260 = true ∨ a 179 = true) → (a 246 = false ∨ a 250 = true ∨ a 288 = true) → (a 21 = false ∨ a 22 = false ∨ a 116 = true) → (a 250 = false ∨ a 21 = true) → (a 237 = true ∨ a 179 = true ∨ a 293 = true ∨ a 298 = true ∨ a 288 = true ∨ a 260 = true ∨ a 22 = false) := by
  intros
  grind
private theorem step4042 (a : Nat → Bool) : (a 57 = false) → (a 240 = false) → (a 5 = false) → (a 113 = false) → (a 87 = true) → (a 287 = false ∨ a 28 = true) → (a 23 = true ∨ a 59 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 260 = false ∨ a 23 = true) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 18 = false ∨ a 22 = false ∨ a 237 = true ∨ a 257 = true) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 276 = false ∨ a 278 = false) → (a 246 = false ∨ a 237 = false) → (a 237 = false ∨ a 179 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 246 = true ∨ a 179 = true ∨ a 20 = false ∨ a 62 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) → (a 34 = true ∨ a 38 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 21 = true ∨ a 116 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 52 = false ∨ a 14 = false ∨ a 38 = true) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) := by
  intros
  grind
private theorem step4045 (a : Nat → Bool) : (a 5 = false) → (a 5 = true ∨ a 6 = true ∨ a 34 = false) → (a 6 = true ∨ a 34 = false) := by
  intros
  grind
private theorem step4046 (a : Nat → Bool) : (a 9 = false) → (a 9 = true ∨ a 10 = true ∨ a 40 = false) → (a 10 = true ∨ a 40 = false) := by
  intros
  grind
private theorem step4047 (a : Nat → Bool) : (a 41 = false) → (a 41 = true ∨ a 42 = true ∨ a 45 = false) → (a 42 = true ∨ a 45 = false) := by
  intros
  grind
private theorem step4048 (a : Nat → Bool) : (a 41 = false) → (a 41 = true ∨ a 43 = true ∨ a 46 = false) → (a 43 = true ∨ a 46 = false) := by
  intros
  grind
private theorem step4050 (a : Nat → Bool) : (a 39 = false) → (a 39 = true ∨ a 45 = true ∨ a 52 = false) → (a 45 = true ∨ a 52 = false) := by
  intros
  grind
private theorem step4052 (a : Nat → Bool) : (a 17 = false) → (a 17 = true ∨ a 18 = true ∨ a 56 = false) → (a 18 = true ∨ a 56 = false) := by
  intros
  grind
private theorem step4053 (a : Nat → Bool) : (a 57 = false) → (a 57 = true ∨ a 58 = true ∨ a 61 = false) → (a 58 = true ∨ a 61 = false) := by
  intros
  grind
private theorem step4054 (a : Nat → Bool) : (a 57 = false) → (a 57 = true ∨ a 59 = true ∨ a 62 = false) → (a 59 = true ∨ a 62 = false) := by
  intros
  grind
private theorem step4055 (a : Nat → Bool) : (a 68 = true) → (a 64 = true ∨ a 66 = true ∨ a 68 = false) → (a 64 = true ∨ a 66 = true) := by
  intros
  grind
private theorem step4057 (a : Nat → Bool) : (a 74 = true) → (a 60 = true ∨ a 70 = true ∨ a 74 = false) → (a 60 = true ∨ a 70 = true) := by
  intros
  grind
private theorem step4058 (a : Nat → Bool) : (a 74 = true) → (a 61 = true ∨ a 69 = true ∨ a 74 = false) → (a 61 = true ∨ a 69 = true) := by
  intros
  grind
private theorem step4060 (a : Nat → Bool) : (a 63 = false) → (a 63 = true ∨ a 69 = true ∨ a 76 = false) → (a 69 = true ∨ a 76 = false) := by
  intros
  grind
private theorem step4065 (a : Nat → Bool) : (a 87 = true) → (a 51 = true ∨ a 76 = true ∨ a 87 = false) → (a 51 = true ∨ a 76 = true) := by
  intros
  grind
private theorem step4069 (a : Nat → Bool) : (a 87 = true) → (a 52 = true ∨ a 75 = true ∨ a 87 = false) → (a 52 = true ∨ a 75 = true) := by
  intros
  grind
private theorem step4074 (a : Nat → Bool) : (a 97 = false) → (a 97 = true ∨ a 99 = true ∨ a 101 = false) → (a 99 = true ∨ a 101 = false) := by
  intros
  grind
private theorem step4075 (a : Nat → Bool) : (a 97 = false) → (a 97 = true ∨ a 100 = true ∨ a 102 = false) → (a 100 = true ∨ a 102 = false) := by
  intros
  grind
private theorem step4077 (a : Nat → Bool) : (a 95 = false) → (a 95 = true ∨ a 101 = true ∨ a 107 = false) → (a 101 = true ∨ a 107 = false) := by
  intros
  grind
private theorem step4078 (a : Nat → Bool) : (a 95 = false) → (a 95 = true ∨ a 102 = true ∨ a 108 = false) → (a 102 = true ∨ a 108 = false) := by
  intros
  grind
private theorem step4080 (a : Nat → Bool) : (a 113 = false) → (a 113 = true ∨ a 115 = true ∨ a 117 = false) → (a 115 = true ∨ a 117 = false) := by
  intros
  grind
private theorem step4081 (a : Nat → Bool) : (a 113 = false) → (a 113 = true ∨ a 116 = true ∨ a 118 = false) → (a 116 = true ∨ a 118 = false) := by
  intros
  grind
private theorem step4083 (a : Nat → Bool) : (a 125 = true) → (a 121 = true ∨ a 123 = true ∨ a 125 = false) → (a 121 = true ∨ a 123 = true) := by
  intros
  grind
private theorem step4085 (a : Nat → Bool) : (a 131 = true) → (a 117 = true ∨ a 127 = true ∨ a 131 = false) → (a 117 = true ∨ a 127 = true) := by
  intros
  grind
private theorem step4086 (a : Nat → Bool) : (a 131 = true) → (a 118 = true ∨ a 126 = true ∨ a 131 = false) → (a 118 = true ∨ a 126 = true) := by
  intros
  grind
private theorem step4087 (a : Nat → Bool) : (a 119 = false) → (a 119 = true ∨ a 126 = true ∨ a 132 = false) → (a 126 = true ∨ a 132 = false) := by
  intros
  grind
private theorem step4088 (a : Nat → Bool) : (a 119 = false) → (a 119 = true ∨ a 127 = true ∨ a 133 = false) → (a 127 = true ∨ a 133 = false) := by
  intros
  grind
private theorem step4091 (a : Nat → Bool) : (a 143 = true) → (a 107 = true ∨ a 133 = true ∨ a 143 = false) → (a 107 = true ∨ a 133 = true) := by
  intros
  grind
private theorem step4093 (a : Nat → Bool) : (a 143 = true) → (a 108 = true ∨ a 132 = true ∨ a 143 = false) → (a 108 = true ∨ a 132 = true) := by
  intros
  grind
private theorem step4098 (a : Nat → Bool) : (a 200 = false) → (a 10 = false ∨ a 200 = true ∨ a 217 = true ∨ a 279 = true) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) := by
  intros
  grind
private theorem step4099 (a : Nat → Bool) : (a 240 = false) → (a 18 = false ∨ a 240 = true ∨ a 257 = true ∨ a 278 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) := by
  intros
  grind
private theorem step4100 (a : Nat → Bool) : (a 64 = true ∨ a 70 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 30 = true ∨ a 67 = false) → (a 52 = true ∨ a 75 = true) → (a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false) → (a 31 = false ∨ a 30 = false ∨ a 29 = false ∨ a 15 = false) → (a 45 = true ∨ a 52 = false) → (a 217 = false ∨ a 14 = true) → (a 15 = true ∨ a 43 = false) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 64 = true ∨ a 29 = false ∨ a 279 = true ∨ a 61 = true ∨ a 31 = false ∨ a 22 = false ∨ a 69 = false) := by
  intros
  grind
private theorem step4101 (a : Nat → Bool) : (a 282 = false ∨ a 27 = true) → (a 28 = true ∨ a 124 = false) → (a 26 = true ∨ a 122 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 279 = false ∨ a 26 = true) → (a 276 = false ∨ a 26 = true) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 64 = true ∨ a 29 = false ∨ a 279 = true ∨ a 61 = true ∨ a 31 = false ∨ a 22 = false ∨ a 69 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 270 = false ∨ a 272 = false) → (a 270 = false ∨ a 25 = true) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 291 = false ∨ a 292 = false) → (a 292 = false ∨ a 293 = false) → (a 31 = false ∨ a 22 = false ∨ a 127 = true ∨ a 288 = true ∨ a 282 = true ∨ a 293 = true ∨ a 291 = true ∨ a 224 = true) → (a 224 = true ∨ a 27 = true ∨ a 26 = true ∨ a 61 = true ∨ a 31 = false ∨ a 22 = false ∨ a 69 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4102 (a : Nat → Bool) : (a 15 = false ∨ a 14 = false ∨ a 31 = false) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) := by
  intros
  grind
private theorem step4103 (a : Nat → Bool) : (a 18 = true ∨ a 56 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = true ∨ a 59 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 263 = false ∨ a 23 = true) → (a 260 = false ∨ a 23 = true) → (a 69 = true ∨ a 56 = true) → (a 237 = false ∨ a 18 = true) → (a 289 = false ∨ a 28 = true) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 26 = true ∨ a 122 = false) → (a 275 = false ∨ a 26 = true) → (a 276 = false ∨ a 26 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 221 = false ∨ a 15 = true) → (a 224 = false ∨ a 15 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 224 = true ∨ a 27 = true ∨ a 26 = true ∨ a 61 = true ∨ a 31 = false ∨ a 22 = false ∨ a 69 = false ∨ a 28 = true) → (a 25 = false ∨ a 27 = false ∨ a 29 = false ∨ a 31 = false) → (a 31 = false ∨ a 30 = false ∨ a 29 = false ∨ a 27 = false) → (a 292 = false ∨ a 25 = true) → (a 295 = false ∨ a 30 = true) → (a 298 = false ∨ a 30 = true) → (a 282 = false ∨ a 276 = true ∨ a 275 = true ∨ a 287 = true ∨ a 292 = true) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 291 = false ∨ a 293 = false) → (a 291 = false ∨ a 294 = false) → (a 237 = true ∨ a 179 = true ∨ a 293 = true ∨ a 298 = true ∨ a 288 = true ∨ a 260 = true ∨ a 22 = false) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 179 = false ∨ a 6 = true) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 26 = true ∨ a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4104 (a : Nat → Bool) : (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 297 = false ∨ a 30 = true) → (a 295 = false ∨ a 30 = true) → (a 30 = true ∨ a 67 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 263 = false ∨ a 23 = true) → (a 23 = true ∨ a 59 = false) → (a 31 = false ∨ a 295 = true ∨ a 22 = false ∨ a 25 = false ∨ a 26 = false ∨ a 291 = true ∨ a 224 = true) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 270 = false ∨ a 25 = true) → (a 282 = false ∨ a 270 = true ∨ a 297 = true ∨ a 67 = true ∨ a 26 = false ∨ a 287 = true ∨ a 59 = true ∨ a 257 = true) → (a 291 = true ∨ a 224 = true ∨ a 26 = false ∨ a 31 = false ∨ a 22 = false ∨ a 257 = true ∨ a 287 = true) := by
  intros
  grind
private theorem step4105 (a : Nat → Bool) : (a 26 = true ∨ a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = true ∨ a 56 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = true ∨ a 59 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 69 = true ∨ a 56 = true) → (a 237 = false ∨ a 18 = true) → (a 28 = true ∨ a 124 = false) → (a 179 = false ∨ a 6 = true) → (a 246 = false ∨ a 179 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 26 = false ∨ a 246 = true ∨ a 31 = false ∨ a 118 = true ∨ a 22 = false ∨ a 69 = false ∨ a 237 = true ∨ a 124 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 179 = false ∨ a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4106 (a : Nat → Bool) : (a 257 = false ∨ a 18 = true) → (a 237 = false ∨ a 18 = true) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 260 = false ∨ a 23 = true) → (a 26 = true ∨ a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false) → (a 298 = false ∨ a 30 = true) → (a 179 = false ∨ a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 237 = true ∨ a 179 = true ∨ a 293 = true ∨ a 298 = true ∨ a 288 = true ∨ a 260 = true ∨ a 22 = false) → (a 291 = false ∨ a 293 = false) → (a 293 = false ∨ a 29 = true) → (a 293 = false ∨ a 21 = true) → (a 291 = true ∨ a 224 = true ∨ a 26 = false ∨ a 31 = false ∨ a 22 = false ∨ a 257 = true ∨ a 287 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 224 = false ∨ a 15 = true) → (a 25 = true ∨ a 122 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 99 = true ∨ a 101 = false) → (a 127 = true ∨ a 133 = false) → (a 101 = true ∨ a 107 = false) → (a 107 = true ∨ a 133 = true) → (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4107 (a : Nat → Bool) : (a 123 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 293 = false ∨ a 294 = false) → (a 293 = false ∨ a 21 = true) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 23 = true ∨ a 59 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 178 = false ∨ a 6 = true) → (a 34 = true ∨ a 38 = false) → (a 100 = false ∨ a 29 = false ∨ a 294 = true ∨ a 38 = true ∨ a 178 = true ∨ a 61 = true ∨ a 21 = false ∨ a 28 = true) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 126 = true ∨ a 132 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 13 = false ∨ a 21 = false ∨ a 29 = false ∨ a 126 = false ∨ a 28 = true) → (a 25 = true ∨ a 122 = false) → (a 13 = true ∨ a 30 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 30 = true ∨ a 67 = false) → (a 52 = false ∨ a 14 = false ∨ a 38 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 293 = false ∨ a 29 = false ∨ a 123 = true ∨ a 22 = false ∨ a 56 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4108 (a : Nat → Bool) : (a 18 = true ∨ a 56 = false) → (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 224 = false ∨ a 31 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 293 = false ∨ a 29 = false ∨ a 123 = true ∨ a 22 = false ∨ a 56 = true ∨ a 28 = true) → (a 237 = false ∨ a 18 = true) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 21 = false ∨ a 22 = false ∨ a 116 = true) → (a 23 = true ∨ a 59 = false) → (a 260 = false ∨ a 23 = true) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 245 = false ∨ a 246 = false) → (a 6 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 298 = false ∨ a 61 = true ∨ a 21 = false ∨ a 22 = false ∨ a 28 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 179 = false ∨ a 6 = true) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4109 (a : Nat → Bool) : (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 271 = false ∨ a 380 = false ∨ a 386 = false) → (a 280 = false ∨ a 386 = true ∨ a 383 = false) → (a 279 = false ∨ a 384 = true ∨ a 383 = true ∨ a 336 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 280 = false ∨ a 387 = false ∨ a 384 = true) → (a 271 = false ∨ a 381 = true ∨ a 380 = false ∨ a 387 = true) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 414 = false ∨ a 383 = true) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 407 = false ∨ a 344 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = false ∨ a 388 = true) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 394 = true ∨ a 384 = true ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4110 (a : Nat → Bool) : (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 271 = false ∨ a 380 = false ∨ a 386 = false) → (a 280 = false ∨ a 386 = true ∨ a 383 = false) → (a 414 = false ∨ a 383 = true) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 407 = false ∨ a 344 = true) → (a 280 = false ∨ a 387 = false ∨ a 384 = true) → (a 279 = false ∨ a 384 = true ∨ a 383 = true ∨ a 336 = false) → (a 271 = false ∨ a 381 = true ∨ a 380 = false ∨ a 387 = true) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 408 = false ∨ a 348 = true) → (a 394 = true ∨ a 384 = true ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 271 = false ∨ a 382 = false ∨ a 413 = false ∨ a 388 = false) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 384 = true ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4111 (a : Nat → Bool) : (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 384 = true ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 280 = false ∨ a 387 = true ∨ a 384 = false) → (a 271 = false ∨ a 381 = false ∨ a 380 = false ∨ a 387 = false) → (a 413 = false ∨ a 381 = true) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 205 = false ∨ a 341 = false ∨ a 344 = true) → (a 216 = false ∨ a 347 = true ∨ a 341 = true) → (a 271 = false ∨ a 380 = false ∨ a 386 = false) → (a 280 = false ∨ a 386 = true ∨ a 383 = false) → (a 279 = false ∨ a 384 = false ∨ a 383 = true ∨ a 336 = true) → (a 197 = false ∨ a 336 = false ∨ a 348 = true) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 414 = false ∨ a 383 = true) → (a 407 = false ∨ a 344 = true) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = false ∨ a 343 = false) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 394 = false ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4112 (a : Nat → Bool) : (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 271 = false ∨ a 380 = false ∨ a 386 = false) → (a 407 = false ∨ a 344 = true) → (a 205 = false ∨ a 341 = false ∨ a 344 = true) → (a 280 = false ∨ a 386 = true ∨ a 383 = false) → (a 216 = false ∨ a 347 = true ∨ a 341 = true) → (a 414 = false ∨ a 383 = true) → (a 384 = true ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 279 = false ∨ a 384 = false ∨ a 383 = true ∨ a 336 = true) → (a 280 = false ∨ a 387 = true ∨ a 384 = false) → (a 197 = false ∨ a 336 = false ∨ a 348 = true) → (a 271 = false ∨ a 381 = false ∨ a 380 = false ∨ a 387 = false) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 413 = false ∨ a 381 = true) → (a 394 = false ∨ a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = true ∨ a 408 = false ∨ a 343 = true) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4113 (a : Nat → Bool) : (a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 413 = false ∨ a 380 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = true ∨ a 407 = false ∨ a 394 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 394 = true ∨ a 407 = false ∨ a 408 = true ∨ a 414 = true ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4114 (a : Nat → Bool) : (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true) → (a 102 = true ∨ a 108 = false) → (a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 18 = true ∨ a 56 = false) → (a 56 = true ∨ a 62 = false) → (a 224 = false ∨ a 31 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 118 = true ∨ a 126 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 118 = true ∨ a 123 = true ∨ a 25 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 289 = false ∨ a 28 = true) → (a 42 = true ∨ a 45 = false) → (a 13 = false ∨ a 29 = false ∨ a 214 = true ∨ a 294 = true) → (a 214 = false ∨ a 217 = false ∨ a 42 = false ∨ a 289 = true) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 197 = false ∨ a 199 = false) → (a 272 = false ∨ a 214 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 281 = false ∨ a 292 = false) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 178 = false ∨ a 6 = true) → (a 69 = true ∨ a 56 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 297 = false ∨ a 30 = true) → (a 253 = false ∨ a 21 = true) → (a 302 = false ∨ a 31 = true) → (a 301 = false ∨ a 31 = true) → (a 238 = false ∨ a 18 = true) → (a 287 = false ∨ a 28 = true) → (a 285 = false ∨ a 28 = true) → (a 266 = false ∨ a 24 = true) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 392 = false ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 214 = false ∨ a 344 = true ∨ a 392 = true) → (a 413 = false ∨ a 380 = true) → (a 271 = false ∨ a 380 = true ∨ a 386 = true) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) → (a 38 = true ∨ a 178 = true ∨ a 414 = false ∨ a 30 = true ∨ a 14 = false ∨ a 13 = false ∨ a 26 = false ∨ a 25 = false ∨ a 302 = true ∨ a 301 = true ∨ a 253 = true ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 289 = true ∨ a 287 = true ∨ a 285 = true ∨ a 413 = true) → (a 280 = false ∨ a 386 = false ∨ a 383 = true) → (a 408 = false ∨ a 347 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 279 = false ∨ a 384 = true ∨ a 383 = false ∨ a 336 = true) → (a 197 = false ∨ a 336 = false ∨ a 348 = true) → (a 216 = false ∨ a 348 = false ∨ a 347 = true ∨ a 342 = true) → (a 205 = false ∨ a 342 = false ∨ a 345 = true) → (a 344 = false ∨ a 345 = false ∨ a 407 = true) → (a 394 = true ∨ a 407 = false ∨ a 408 = true ∨ a 414 = true ∨ a 271 = false ∨ a 280 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = false ∨ a 407 = false ∨ a 394 = false) → (a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 24 = true ∨ a 294 = true ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4115 (a : Nat → Bool) : (a 197 = false ∨ a 335 = false ∨ a 347 = true) → (a 216 = false ∨ a 347 = true ∨ a 341 = true) → (a 279 = false ∨ a 383 = true ∨ a 335 = true) → (a 205 = false ∨ a 341 = false ∨ a 344 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 344 = false ∨ a 345 = false ∨ a 407 = true) → (a 266 = false ∨ a 378 = false ∨ a 384 = true) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 214 = false ∨ a 345 = true ∨ a 344 = false ∨ a 393 = true) → (a 270 = false ∨ a 381 = false ∨ a 380 = true ∨ a 378 = true) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 347 = true ∨ a 407 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4116 (a : Nat → Bool) : (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 214 = false ∨ a 346 = false ∨ a 407 = false ∨ a 394 = false) → (a 347 = true ∨ a 407 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 214 = false ∨ a 344 = true ∨ a 392 = true) → (a 216 = false ∨ a 348 = true ∨ a 347 = false ∨ a 342 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 205 = false ∨ a 342 = false ∨ a 345 = true) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 214 = false ∨ a 345 = false ∨ a 344 = true ∨ a 393 = true) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 408 = true ∨ a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) := by
  intros
  grind
private theorem step4117 (a : Nat → Bool) : (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 408 = true ∨ a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 408 = false ∨ a 347 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = false ∨ a 343 = false) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 407 = false ∨ a 344 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) := by
  intros
  grind
private theorem step4118 (a : Nat → Bool) : (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 347 = true ∨ a 407 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 214 = false ∨ a 344 = true ∨ a 392 = true) → (a 216 = false ∨ a 349 = true ∨ a 408 = false ∨ a 343 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 216 = false ∨ a 348 = true ∨ a 347 = false ∨ a 342 = true) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 205 = false ∨ a 342 = false ∨ a 345 = true) → (a 214 = false ∨ a 345 = false ∨ a 344 = true ∨ a 393 = true) → (a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) := by
  intros
  grind
private theorem step4119 (a : Nat → Bool) : (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 407 = false ∨ a 344 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = false ∨ a 394 = true) → (a 100 = false ∨ a 294 = true ∨ a 344 = false ∨ a 347 = false) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 408 = false ∨ a 347 = true) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) := by
  intros
  grind
private theorem step4120 (a : Nat → Bool) : (a 413 = false ∨ a 380 = true) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 413 = false ∨ a 381 = true) → (a 270 = false ∨ a 381 = false ∨ a 380 = false ∨ a 378 = false) → (a 266 = false ∨ a 378 = true ∨ a 384 = false) → (a 279 = false ∨ a 384 = true ∨ a 383 = true ∨ a 336 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 407 = false ∨ a 344 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true) → (a 270 = false ∨ a 382 = true ∨ a 413 = false ∨ a 379 = true) → (a 205 = false ∨ a 343 = false ∨ a 346 = true) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true) → (a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true) → (a 197 = false ∨ a 337 = false ∨ a 349 = true) → (a 394 = true ∨ a 413 = false ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) := by
  intros
  grind
private theorem step4121 (a : Nat → Bool) : (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 221 = false ∨ a 15 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 413 = true ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 413 = false ∨ a 380 = true) → (a 413 = false ∨ a 381 = true) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 270 = false ∨ a 381 = false ∨ a 380 = false ∨ a 378 = false) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 214 = false ∨ a 344 = false ∨ a 392 = false) → (a 266 = false ∨ a 378 = true ∨ a 384 = false) → (a 407 = false ∨ a 344 = true) → (a 279 = false ∨ a 384 = true ∨ a 383 = true ∨ a 336 = false) → (a 197 = false ∨ a 336 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 394 = true ∨ a 413 = false ∨ a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 205 = false ∨ a 214 = false) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false) → (a 270 = false ∨ a 382 = false ∨ a 413 = false ∨ a 379 = false) → (a 205 = false ∨ a 343 = true ∨ a 346 = false) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false) → (a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false) → (a 197 = false ∨ a 337 = true ∨ a 349 = false) → (a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) := by
  intros
  grind
private theorem step4122 (a : Nat → Bool) : (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true) → (a 102 = true ∨ a 108 = false) → (a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 18 = true ∨ a 56 = false) → (a 56 = true ∨ a 62 = false) → (a 224 = false ∨ a 31 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 118 = true ∨ a 126 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 118 = true ∨ a 123 = true ∨ a 25 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 42 = true ∨ a 45 = false) → (a 221 = false ∨ a 15 = true) → (a 69 = true ∨ a 56 = true) → (a 238 = false ∨ a 18 = true) → (a 237 = false ∨ a 18 = true) → (a 289 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 13 = false ∨ a 29 = false ∨ a 214 = true ∨ a 294 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 272 = false ∨ a 214 = false) → (a 214 = false ∨ a 217 = false ∨ a 42 = false ∨ a 289 = true) → (a 205 = false ∨ a 216 = true ∨ a 289 = true) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) → (a 276 = false ∨ a 279 = false) → (a 24 = true ∨ a 294 = true ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 414 = true ∨ a 266 = false ∨ a 270 = false ∨ a 279 = false ∨ a 197 = false ∨ a 292 = false ∨ a 216 = false ∨ a 214 = false ∨ a 294 = true ∨ a 100 = false) → (a 414 = false ∨ a 383 = true) → (a 21 = true ∨ a 22 = false ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 237 = true ∨ a 28 = true ∨ a 413 = true ∨ a 414 = false) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 413 = false ∨ a 380 = true) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 294 = true ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4123 (a : Nat → Bool) : (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true) → (a 102 = true ∨ a 108 = false) → (a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 18 = true ∨ a 56 = false) → (a 56 = true ∨ a 62 = false) → (a 224 = false ∨ a 31 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 118 = true ∨ a 126 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 118 = true ∨ a 123 = true ∨ a 25 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 42 = true ∨ a 45 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 294 = true ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 205 = false ∨ a 294 = false) → (a 12 = false ∨ a 13 = false ∨ a 205 = true ∨ a 210 = true) → (a 210 = false ∨ a 216 = false) → (a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true) → (a 206 = false ∨ a 197 = false) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 217 = false ∨ a 279 = false) → (a 10 = false ∨ a 26 = false ∨ a 199 = true ∨ a 279 = true) → (a 266 = false ∨ a 199 = false) → (a 280 = false ∨ a 199 = false) → (a 292 = false ∨ a 294 = false) → (a 69 = true ∨ a 56 = true) → (a 238 = false ∨ a 18 = true) → (a 237 = false ∨ a 18 = true) → (a 414 = false ∨ a 383 = true) → (a 21 = true ∨ a 22 = false ∨ a 69 = false ∨ a 62 = true ∨ a 238 = true ∨ a 237 = true ∨ a 28 = true ∨ a 413 = true ∨ a 414 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 413 = false ∨ a 380 = true) → (a 414 = false ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4124 (a : Nat → Bool) : (a 413 = false ∨ a 380 = true) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 294 = false ∨ a 393 = true ∨ a 345 = false) → (a 210 = false ∨ a 345 = true ∨ a 344 = true ∨ a 342 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 407 = false ∨ a 344 = true) → (a 272 = false ∨ a 382 = false ∨ a 413 = false ∨ a 394 = false) → (a 294 = false ∨ a 394 = false ∨ a 346 = true) → (a 265 = false ∨ a 379 = false ∨ a 382 = true) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 276 = false ∨ a 385 = false ∨ a 414 = true ∨ a 379 = true) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 199 = false ∨ a 337 = false ∨ a 385 = true) → (a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true) → (a 394 = false ∨ a 265 = false ∨ a 276 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) := by
  intros
  grind
private theorem step4125 (a : Nat → Bool) : (a 413 = false ∨ a 380 = true) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 294 = false ∨ a 393 = true ∨ a 345 = false) → (a 210 = false ∨ a 345 = true ∨ a 344 = true ∨ a 342 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 407 = false ∨ a 344 = true) → (a 270 = false ∨ a 272 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 24 = false ∨ a 25 = false ∨ a 265 = true ∨ a 270 = true) → (a 394 = false ∨ a 265 = false ∨ a 276 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) → (a 272 = false ∨ a 382 = true ∨ a 413 = false ∨ a 394 = true) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 265 = false ∨ a 379 = true ∨ a 382 = false) → (a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false) → (a 276 = false ∨ a 385 = true ∨ a 414 = true ∨ a 379 = false) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 199 = false ∨ a 337 = true ∨ a 385 = false) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 24 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 25 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4126 (a : Nat → Bool) : (a 413 = false ∨ a 380 = true) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 294 = false ∨ a 393 = true ∨ a 345 = false) → (a 210 = false ∨ a 345 = true ∨ a 344 = true ∨ a 342 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 407 = false ∨ a 344 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = false ∨ a 394 = true) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 281 = false ∨ a 388 = true ∨ a 382 = false) → (a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false) → (a 275 = false ∨ a 385 = true ∨ a 414 = true ∨ a 388 = false) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 199 = false ∨ a 337 = true ∨ a 385 = false) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 394 = true ∨ a 275 = false ∨ a 281 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) := by
  intros
  grind
private theorem step4127 (a : Nat → Bool) : (a 280 = false ∨ a 199 = false) → (a 292 = false ∨ a 294 = false) → (a 413 = false ∨ a 380 = true) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 294 = false ∨ a 393 = true ∨ a 345 = false) → (a 407 = false ∨ a 344 = true) → (a 210 = false ∨ a 345 = true ∨ a 344 = true ∨ a 342 = false) → (a 206 = false ∨ a 342 = true ∨ a 348 = false) → (a 408 = false ∨ a 348 = true) → (a 24 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 25 = false ∨ a 287 = true) → (a 265 = false ∨ a 24 = true) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 394 = true ∨ a 275 = false ∨ a 281 = false ∨ a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = false ∨ a 394 = false) → (a 294 = false ∨ a 394 = false ∨ a 346 = true) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 199 = false ∨ a 337 = false ∨ a 385 = true) → (a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true) → (a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 64 = false ∨ a 25 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4128 (a : Nat → Bool) : (a 266 = false ∨ a 199 = false) → (a 280 = false ∨ a 199 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 199 = false ∨ a 335 = false ∨ a 383 = true) → (a 281 = false ∨ a 387 = false ∨ a 381 = true) → (a 217 = false ∨ a 347 = true ∨ a 335 = true) → (a 275 = false ∨ a 384 = false ∨ a 383 = true ∨ a 387 = true) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 199 = false ∨ a 336 = false ∨ a 384 = true) → (a 217 = false ∨ a 348 = true ∨ a 347 = false ∨ a 336 = true) → (a 380 = false ∨ a 275 = false ∨ a 281 = false ∨ a 408 = true ∨ a 413 = true ∨ a 199 = false ∨ a 217 = false ∨ a 292 = true ∨ a 122 = false) := by
  intros
  grind
private theorem step4129 (a : Nat → Bool) : (a 280 = false ∨ a 199 = false) → (a 292 = false ∨ a 294 = false) → (a 281 = false ∨ a 27 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 380 = false ∨ a 275 = false ∨ a 281 = false ∨ a 408 = true ∨ a 413 = true ∨ a 199 = false ∨ a 217 = false ∨ a 292 = true ∨ a 122 = false) → (a 281 = false ∨ a 386 = false ∨ a 380 = true) → (a 272 = false ∨ a 380 = true ∨ a 392 = true) → (a 275 = false ∨ a 383 = true ∨ a 386 = true) → (a 294 = false ∨ a 392 = false ∨ a 344 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 344 = false ∨ a 345 = false ∨ a 407 = true) → (a 199 = false ∨ a 336 = false ∨ a 384 = true) → (a 210 = false ∨ a 345 = true ∨ a 344 = false ∨ a 342 = true) → (a 217 = false ∨ a 348 = false ∨ a 347 = true ∨ a 336 = true) → (a 206 = false ∨ a 342 = false ∨ a 348 = true) → (a 281 = false ∨ a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false) := by
  intros
  grind
private theorem step4130 (a : Nat → Bool) : (a 272 = false ∨ a 380 = true ∨ a 392 = true) → (a 265 = false ∨ a 377 = false ∨ a 380 = true) → (a 294 = false ∨ a 392 = false ∨ a 344 = true) → (a 276 = false ∨ a 383 = true ∨ a 377 = true) → (a 344 = false ∨ a 345 = false ∨ a 407 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 276 = false ∨ a 384 = true ∨ a 383 = false ∨ a 378 = true) → (a 294 = false ∨ a 393 = false ∨ a 345 = true) → (a 265 = false ∨ a 378 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = true ∨ a 393 = true) → (a 380 = true ∨ a 276 = false ∨ a 265 = false ∨ a 407 = true ∨ a 414 = true ∨ a 272 = false ∨ a 294 = false) := by
  intros
  grind
private theorem step4131 (a : Nat → Bool) : (a 266 = false ∨ a 199 = false) → (a 280 = false ∨ a 199 = false) → (a 270 = false ∨ a 272 = false) → (a 292 = false ∨ a 294 = false) → (a 25 = true ∨ a 122 = false) → (a 281 = false ∨ a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 265 = false ∨ a 24 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 380 = true ∨ a 276 = false ∨ a 265 = false ∨ a 407 = true ∨ a 414 = true ∨ a 272 = false ∨ a 294 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 199 = false ∨ a 335 = false ∨ a 383 = true) → (a 265 = false ∨ a 378 = false ∨ a 381 = true) → (a 217 = false ∨ a 347 = true ∨ a 335 = true) → (a 276 = false ∨ a 384 = false ∨ a 383 = true ∨ a 378 = true) → (a 347 = false ∨ a 348 = false ∨ a 408 = true) → (a 199 = false ∨ a 336 = false ∨ a 384 = true) → (a 217 = false ∨ a 348 = true ∨ a 347 = false ∨ a 336 = true) → (a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4132 (a : Nat → Bool) : (a 265 = false ∨ a 24 = true) → (a 265 = false ∨ a 379 = true ∨ a 382 = false) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 276 = false ∨ a 385 = true ∨ a 414 = true ∨ a 379 = false) → (a 265 = false ∨ a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) := by
  intros
  grind
private theorem step4133 (a : Nat → Bool) : (a 265 = false ∨ a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 388 = true ∨ a 382 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 385 = true ∨ a 414 = true ∨ a 388 = false) → (a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 280 = true ∨ a 270 = true ∨ a 292 = true ∨ a 26 = false ∨ a 25 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4134 (a : Nat → Bool) : (a 292 = false ∨ a 294 = false) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 380 = false ∨ a 275 = false ∨ a 281 = false ∨ a 408 = true ∨ a 413 = true ∨ a 199 = false ∨ a 217 = false ∨ a 292 = true ∨ a 122 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 217 = false ∨ a 349 = false ∨ a 408 = false ∨ a 337 = false) → (a 407 = false ∨ a 344 = true) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 380 = false ∨ a 275 = false ∨ a 281 = false ∨ a 337 = false ∨ a 346 = false ∨ a 413 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 122 = false) := by
  intros
  grind
private theorem step4135 (a : Nat → Bool) : (a 280 = false ∨ a 199 = false) → (a 281 = false ∨ a 27 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 380 = false ∨ a 275 = false ∨ a 281 = false ∨ a 337 = false ∨ a 346 = false ∨ a 413 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 122 = false) → (a 281 = false ∨ a 386 = false ∨ a 380 = true) → (a 275 = false ∨ a 383 = true ∨ a 386 = true) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 408 = false ∨ a 347 = true) → (a 281 = false ∨ a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 210 = false ∨ a 346 = false ∨ a 407 = false ∨ a 343 = false) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 281 = false ∨ a 337 = false ∨ a 346 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false) := by
  intros
  grind
private theorem step4136 (a : Nat → Bool) : (a 265 = false ∨ a 377 = false ∨ a 380 = true) → (a 380 = true ∨ a 276 = false ∨ a 265 = false ∨ a 407 = true ∨ a 414 = true ∨ a 272 = false ∨ a 294 = false) → (a 276 = false ∨ a 383 = true ∨ a 377 = true) → (a 210 = false ∨ a 346 = false ∨ a 407 = false ∨ a 343 = false) → (a 199 = false ∨ a 347 = false ∨ a 383 = false) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 408 = false ∨ a 347 = true) → (a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false) → (a 380 = true ∨ a 276 = false ∨ a 265 = false ∨ a 337 = false ∨ a 346 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) := by
  intros
  grind
private theorem step4137 (a : Nat → Bool) : (a 280 = false ∨ a 199 = false) → (a 270 = false ∨ a 272 = false) → (a 292 = false ∨ a 294 = false) → (a 25 = true ∨ a 122 = false) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 294 = false ∨ a 394 = false ∨ a 346 = true) → (a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 280 = true ∨ a 270 = true ∨ a 292 = true ∨ a 26 = false ∨ a 25 = false ∨ a 287 = true) → (a 199 = false ∨ a 337 = true ∨ a 385 = false) → (a 281 = false ∨ a 337 = false ∨ a 346 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 265 = false ∨ a 24 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 380 = true ∨ a 276 = false ∨ a 265 = false ∨ a 337 = false ∨ a 346 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 294 = false ∨ a 392 = true ∨ a 344 = false) → (a 407 = false ∨ a 344 = true) → (a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true) → (a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 217 = false ∨ a 349 = false ∨ a 408 = false ∨ a 337 = false) → (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4138 (a : Nat → Bool) : (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 408 = true ∨ a 407 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false) → (a 217 = false ∨ a 349 = true ∨ a 408 = false ∨ a 337 = true) → (a 206 = false ∨ a 343 = true ∨ a 349 = false) → (a 407 = true ∨ a 337 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4139 (a : Nat → Bool) : (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 294 = false ∨ a 394 = true ∨ a 346 = false) → (a 407 = true ∨ a 337 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 407 = false ∨ a 344 = true) → (a 210 = false ∨ a 346 = true ∨ a 407 = false ∨ a 343 = true) → (a 210 = false ∨ a 344 = false ∨ a 341 = false) → (a 206 = false ∨ a 343 = false ∨ a 349 = true) → (a 206 = false ∨ a 341 = true ∨ a 347 = false) → (a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true) → (a 408 = false ∨ a 347 = true) → (a 337 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4140 (a : Nat → Bool) : (a 265 = false ∨ a 24 = true) → (a 265 = false ∨ a 379 = false ∨ a 382 = true) → (a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true) → (a 276 = false ∨ a 385 = false ∨ a 414 = true ∨ a 379 = true) → (a 265 = false ∨ a 385 = false ∨ a 382 = true ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) := by
  intros
  grind
private theorem step4141 (a : Nat → Bool) : (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 123 = true ∨ a 127 = false) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true) → (a 102 = true ∨ a 108 = false) → (a 100 = true ∨ a 102 = false) → (a 14 = true ∨ a 100 = false) → (a 13 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 18 = true ∨ a 56 = false) → (a 56 = true ∨ a 62 = false) → (a 224 = false ∨ a 31 = true) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 118 = true ∨ a 126 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 118 = true ∨ a 123 = true ∨ a 25 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 42 = true ∨ a 45 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 69 = true ∨ a 56 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 253 = false ∨ a 21 = true) → (a 301 = false ∨ a 31 = true) → (a 287 = false ∨ a 28 = true) → (a 285 = false ∨ a 28 = true) → (a 294 = true ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 205 = false ∨ a 294 = false) → (a 214 = false ∨ a 294 = false) → (a 292 = false ∨ a 294 = false) → (a 12 = false ∨ a 13 = false ∨ a 205 = true ∨ a 210 = true) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 210 = false ∨ a 216 = false) → (a 270 = false ∨ a 272 = false) → (a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true) → (a 206 = false ∨ a 197 = false) → (a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true) → (a 217 = false ∨ a 279 = false) → (a 10 = false ∨ a 26 = false ∨ a 199 = true ∨ a 279 = true) → (a 280 = false ∨ a 199 = false) → (a 414 = false ∨ a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 413 = false ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 64 = false ∨ a 25 = false ∨ a 287 = true) → (a 394 = false ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 337 = true ∨ a 413 = true ∨ a 414 = true ∨ a 199 = false ∨ a 217 = false ∨ a 206 = false ∨ a 272 = false ∨ a 210 = false ∨ a 294 = false ∨ a 26 = false ∨ a 122 = false ∨ a 287 = true) → (a 199 = false ∨ a 337 = false ∨ a 385 = true) → (a 265 = false ∨ a 385 = false ∨ a 382 = true ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true) → (a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4142 (a : Nat → Bool) : (a 31 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 21 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 26 = false ∨ a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4143 (a : Nat → Bool) : (a 28 = true ∨ a 124 = false) → (a 22 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 22 = true ∨ a 28 = true ∨ a 122 = true ∨ a 293 = true) → (a 25 = false ∨ a 29 = false ∨ a 22 = true ∨ a 28 = true) → (a 293 = false ∨ a 29 = true) → (a 26 = true ∨ a 22 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4144 (a : Nat → Bool) : (a 22 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 126 = true) → (a 28 = true ∨ a 124 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 22 = true ∨ a 28 = true ∨ a 122 = true ∨ a 293 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 293 = false ∨ a 29 = true) → (a 293 = false ∨ a 21 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 108 = true ∨ a 132 = true) → (a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false) → (a 102 = true ∨ a 108 = false) → (a 13 = true ∨ a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 122 = true ∨ a 22 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4145 (a : Nat → Bool) : (a 22 = true ∨ a 116 = false) → (a 116 = true ∨ a 118 = false) → (a 26 = true ∨ a 22 = true ∨ a 28 = true) → (a 122 = true ∨ a 22 = true ∨ a 28 = true) → (a 25 = true ∨ a 122 = false) → (a 22 = true ∨ a 118 = true ∨ a 122 = false ∨ a 26 = false ∨ a 28 = true ∨ a 29 = true) → (a 25 = false ∨ a 29 = false ∨ a 22 = true ∨ a 28 = true) → (a 22 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4147 (a : Nat → Bool) : (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 51 = true ∨ a 76 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) := by
  intros
  grind
private theorem step4148 (a : Nat → Bool) : (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 20 = true ∨ a 59 = false) → (a 23 = true ∨ a 59 = false) → (a 22 = false ∨ a 23 = false ∨ a 20 = false ∨ a 18 = false) → (a 59 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4149 (a : Nat → Bool) : (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 6 = false ∨ a 23 = false) → (a 15 = false ∨ a 23 = false) → (a 6 = true ∨ a 34 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 52 = true ∨ a 75 = true) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4150 (a : Nat → Bool) : (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 15 = true ∨ a 43 = false) → (a 224 = false ∨ a 15 = true) → (a 43 = true ∨ a 46 = false) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 52 = true ∨ a 75 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4151 (a : Nat → Bool) : (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 27 = false ∨ a 382 = true ∨ a 413 = true ∨ a 385 = false ∨ a 281 = true ∨ a 275 = true ∨ a 122 = false) := by
  intros
  grind
private theorem step4152 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 245 = false ∨ a 293 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 281 = false ∨ a 292 = false) → (a 298 = false ∨ a 30 = true) → (a 260 = false ∨ a 23 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 179 = false ∨ a 6 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 275 = false ∨ a 278 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 237 = false ∨ a 238 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 224 = false ∨ a 31 = true) → (a 289 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 210 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 14 = true) → (a 14 = false ∨ a 99 = true) → (a 46 = false ∨ a 52 = true) → (a 40 = false ∨ a 43 = false ∨ a 46 = true) → (a 10 = false ∨ a 40 = true) → (a 199 = false ∨ a 10 = true) → (a 297 = false ∨ a 30 = true) → (a 122 = false ∨ a 126 = true) → (a 27 = false ∨ a 382 = true ∨ a 413 = true ∨ a 385 = false ∨ a 281 = true ∨ a 275 = true ∨ a 122 = false) → (a 280 = false ∨ a 27 = true) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 382 = true ∨ a 413 = true ∨ a 385 = false ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4153 (a : Nat → Bool) : (a 270 = false ∨ a 380 = true ∨ a 377 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 266 = false ∨ a 377 = false ∨ a 383 = true) → (a 253 = false ∨ a 368 = true ∨ a 392 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 278 = false ∨ a 384 = true ∨ a 383 = false ∨ a 360 = true) → (a 412 = false ∨ a 371 = true) → (a 237 = false ∨ a 360 = false ∨ a 372 = true) → (a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true) → (a 256 = false ∨ a 372 = false ∨ a 371 = true ∨ a 366 = true) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 253 = false ∨ a 370 = false ∨ a 411 = false ∨ a 394 = false) → (a 368 = false ∨ a 369 = false ∨ a 411 = true) → (a 380 = true ∨ a 266 = false ∨ a 270 = false ∨ a 394 = false ∨ a 373 = false ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false) := by
  intros
  grind
private theorem step4154 (a : Nat → Bool) : (a 276 = false ∨ a 278 = false) → (a 270 = false ∨ a 24 = true) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 380 = true ∨ a 266 = false ∨ a 270 = false ∨ a 394 = false ∨ a 373 = false ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 278 = false ∨ a 383 = true ∨ a 359 = true) → (a 411 = false ∨ a 368 = true) → (a 253 = false ∨ a 369 = false ∨ a 368 = true ∨ a 393 = true) → (a 237 = false ∨ a 359 = false ∨ a 371 = true) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = false ∨ a 366 = true) → (a 256 = false ∨ a 373 = false ∨ a 412 = false ∨ a 367 = false) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 270 = false ∨ a 394 = false ∨ a 413 = true ∨ a 373 = false ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false) := by
  intros
  grind
private theorem step4155 (a : Nat → Bool) : (a 278 = false ∨ a 302 = true ∨ a 27 = false ∨ a 380 = false ∨ a 383 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 278 = false ∨ a 383 = true ∨ a 359 = true) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 237 = false ∨ a 359 = false ∨ a 371 = true) → (a 411 = false ∨ a 368 = true) → (a 253 = false ∨ a 369 = false ∨ a 368 = true ∨ a 393 = true) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 256 = false ∨ a 372 = true ∨ a 371 = false ∨ a 366 = true) → (a 256 = false ∨ a 373 = false ∨ a 412 = false ∨ a 367 = false) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 380 = false ∨ a 27 = false ∨ a 394 = false ∨ a 413 = true ∨ a 373 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true) := by
  intros
  grind
private theorem step4156 (a : Nat → Bool) : (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 260 = false ∨ a 23 = true) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 298 = false ∨ a 30 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 179 = false ∨ a 6 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 278 = false ∨ a 385 = false ∨ a 414 = true ∨ a 361 = true) → (a 237 = false ∨ a 361 = false ∨ a 373 = true) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 245 = false ∨ a 293 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 281 = false ∨ a 292 = false) → (a 275 = false ∨ a 278 = false) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 302 = false ∨ a 31 = true) → (a 224 = false ∨ a 31 = true) → (a 289 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 210 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 14 = true) → (a 14 = false ∨ a 99 = true) → (a 122 = false ∨ a 126 = true) → (a 288 = false ∨ a 28 = true) → (a 382 = true ∨ a 413 = true ∨ a 385 = false ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 270 = false ∨ a 394 = false ∨ a 413 = true ∨ a 373 = false ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 380 = false ∨ a 27 = false ∨ a 394 = false ∨ a 413 = true ∨ a 373 = false ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 271 = false ∨ a 380 = true ∨ a 386 = true) → (a 253 = false ∨ a 368 = true ∨ a 392 = true) → (a 280 = false ∨ a 386 = false ∨ a 383 = true) → (a 245 = false ∨ a 288 = true ∨ a 368 = false ∨ a 371 = false) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 412 = false ∨ a 371 = true) → (a 278 = false ∨ a 384 = true ∨ a 383 = false ∨ a 360 = true) → (a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true) → (a 237 = false ∨ a 360 = false ∨ a 372 = true) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 256 = false ∨ a 372 = false ∨ a 371 = true ∨ a 366 = true) → (a 253 = false ∨ a 370 = false ∨ a 411 = false ∨ a 394 = false) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 368 = false ∨ a 369 = false ∨ a 411 = true) → (a 413 = true ∨ a 385 = false ∨ a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4157 (a : Nat → Bool) : (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 271 = false ∨ a 382 = false ∨ a 413 = false ∨ a 388 = false) → (a 280 = false ∨ a 388 = true ∨ a 385 = false) → (a 27 = false ∨ a 382 = false ∨ a 413 = false ∨ a 385 = false ∨ a 281 = true ∨ a 275 = true ∨ a 122 = false) := by
  intros
  grind
private theorem step4158 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 245 = false ∨ a 293 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 281 = false ∨ a 292 = false) → (a 298 = false ∨ a 30 = true) → (a 260 = false ∨ a 23 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 179 = false ∨ a 6 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 275 = false ∨ a 278 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 237 = false ∨ a 238 = false) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 224 = false ∨ a 31 = true) → (a 289 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 210 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 14 = true) → (a 14 = false ∨ a 99 = true) → (a 46 = false ∨ a 52 = true) → (a 40 = false ∨ a 43 = false ∨ a 46 = true) → (a 10 = false ∨ a 40 = true) → (a 199 = false ∨ a 10 = true) → (a 297 = false ∨ a 30 = true) → (a 122 = false ∨ a 126 = true) → (a 278 = false ∨ a 385 = false ∨ a 414 = true ∨ a 361 = true) → (a 237 = false ∨ a 361 = false ∨ a 373 = true) → (a 413 = true ∨ a 385 = false ∨ a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 413 = false ∨ a 380 = true) → (a 413 = false ∨ a 381 = true) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 292 = false ∨ a 393 = true ∨ a 381 = false) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 411 = false ∨ a 368 = true) → (a 245 = false ∨ a 365 = false ∨ a 368 = true) → (a 253 = false ∨ a 369 = true ∨ a 368 = true ∨ a 393 = false) → (a 256 = false ∨ a 371 = true ∨ a 365 = true) → (a 245 = false ∨ a 366 = true ∨ a 369 = false) → (a 256 = false ∨ a 372 = false ∨ a 371 = false ∨ a 366 = false) → (a 412 = false ∨ a 372 = true) → (a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 27 = false ∨ a 382 = false ∨ a 413 = false ∨ a 385 = false ∨ a 281 = true ∨ a 275 = true ∨ a 122 = false) → (a 280 = false ∨ a 27 = true) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 270 = false ∨ a 382 = false ∨ a 413 = false ∨ a 379 = false) → (a 266 = false ∨ a 379 = true ∨ a 385 = false) → (a 385 = false ∨ a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4159 (a : Nat → Bool) : (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 276 = false ∨ a 278 = false) → (a 270 = false ∨ a 24 = true) → (a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true) → (a 413 = false ∨ a 380 = true) → (a 413 = false ∨ a 381 = true) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 270 = false ∨ a 380 = false ∨ a 377 = false) → (a 270 = false ∨ a 381 = false ∨ a 380 = false ∨ a 378 = false) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 266 = false ∨ a 377 = true ∨ a 383 = false) → (a 266 = false ∨ a 378 = true ∨ a 384 = false) → (a 411 = false ∨ a 368 = true) → (a 278 = false ∨ a 384 = true ∨ a 383 = true ∨ a 360 = false) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 412 = false ∨ a 372 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 270 = false ∨ a 394 = false ∨ a 373 = true ∨ a 385 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false) := by
  intros
  grind
private theorem step4160 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 245 = false ∨ a 293 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 281 = false ∨ a 292 = false) → (a 298 = false ∨ a 30 = true) → (a 260 = false ∨ a 23 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 179 = false ∨ a 6 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 275 = false ∨ a 278 = false) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 302 = false ∨ a 31 = true) → (a 224 = false ∨ a 31 = true) → (a 289 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 210 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 14 = true) → (a 14 = false ∨ a 99 = true) → (a 122 = false ∨ a 126 = true) → (a 292 = false ∨ a 394 = false ∨ a 382 = true) → (a 270 = false ∨ a 394 = false ∨ a 373 = true ∨ a 385 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 26 = false) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true) → (a 413 = false ∨ a 380 = true) → (a 413 = false ∨ a 381 = true) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 278 = false ∨ a 302 = true ∨ a 27 = false ∨ a 380 = false ∨ a 383 = false) → (a 271 = false ∨ a 381 = false ∨ a 380 = false ∨ a 387 = false) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 280 = false ∨ a 387 = true ∨ a 384 = false) → (a 411 = false ∨ a 368 = true) → (a 278 = false ∨ a 384 = true ∨ a 383 = true ∨ a 360 = false) → (a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false) → (a 237 = false ∨ a 360 = true ∨ a 372 = false) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 412 = false ∨ a 372 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 394 = false ∨ a 373 = true ∨ a 385 = true ∨ a 246 = true ∨ a 75 = false ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4161 (a : Nat → Bool) : (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 278 = false ∨ a 302 = true ∨ a 27 = false ∨ a 380 = false ∨ a 383 = false) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 278 = false ∨ a 383 = true ∨ a 359 = true) → (a 411 = false ∨ a 368 = true) → (a 253 = false ∨ a 369 = false ∨ a 368 = true ∨ a 393 = true) → (a 237 = false ∨ a 359 = false ∨ a 371 = true) → (a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 256 = false ∨ a 372 = true ∨ a 371 = false ∨ a 366 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = false ∨ a 367 = true) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 380 = false ∨ a 413 = true ∨ a 27 = false ∨ a 394 = true ∨ a 373 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true) := by
  intros
  grind
private theorem step4162 (a : Nat → Bool) : (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 278 = false ∨ a 385 = true ∨ a 414 = true ∨ a 361 = false) → (a 237 = false ∨ a 361 = true ∨ a 373 = false) → (a 281 = false ∨ a 292 = false) → (a 275 = false ∨ a 278 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 280 = false ∨ a 388 = false ∨ a 385 = true) → (a 271 = false ∨ a 382 = true ∨ a 413 = false ∨ a 388 = true) → (a 380 = false ∨ a 413 = true ∨ a 27 = false ∨ a 394 = true ∨ a 373 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 271 = false ∨ a 380 = true ∨ a 386 = true) → (a 253 = false ∨ a 368 = true ∨ a 392 = true) → (a 280 = false ∨ a 386 = false ∨ a 383 = true) → (a 245 = false ∨ a 288 = true ∨ a 368 = false ∨ a 371 = false) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 412 = false ∨ a 371 = true) → (a 278 = false ∨ a 384 = true ∨ a 383 = false ∨ a 360 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 237 = false ∨ a 360 = false ∨ a 372 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 256 = false ∨ a 372 = false ∨ a 371 = true ∨ a 366 = true) → (a 253 = false ∨ a 370 = true ∨ a 411 = false ∨ a 394 = true) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 368 = false ∨ a 369 = false ∨ a 411 = true) → (a 27 = false ∨ a 394 = true ∨ a 385 = true ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true ∨ a 122 = false ∨ a 288 = true) := by
  intros
  grind
private theorem step4163 (a : Nat → Bool) : (a 270 = false ∨ a 380 = true ∨ a 377 = true) → (a 292 = false ∨ a 392 = false ∨ a 380 = true) → (a 266 = false ∨ a 377 = false ∨ a 383 = true) → (a 253 = false ∨ a 368 = true ∨ a 392 = true) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 278 = false ∨ a 384 = true ∨ a 383 = false ∨ a 360 = true) → (a 412 = false ∨ a 371 = true) → (a 237 = false ∨ a 360 = false ∨ a 372 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false) → (a 256 = false ∨ a 372 = false ∨ a 371 = true ∨ a 366 = true) → (a 245 = false ∨ a 367 = true ∨ a 370 = false) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 253 = false ∨ a 370 = true ∨ a 411 = false ∨ a 394 = true) → (a 368 = false ∨ a 369 = false ∨ a 411 = true) → (a 380 = true ∨ a 266 = false ∨ a 270 = false ∨ a 394 = true ∨ a 373 = true ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false) := by
  intros
  grind
private theorem step4164 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 245 = false ∨ a 293 = false) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 260 = false ∨ a 23 = true) → (a 298 = false ∨ a 30 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 179 = false ∨ a 6 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 237 = false ∨ a 238 = false) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 302 = false ∨ a 31 = true) → (a 224 = false ∨ a 31 = true) → (a 289 = false ∨ a 28 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 210 = false ∨ a 13 = true) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 216 = false ∨ a 14 = true) → (a 14 = false ∨ a 99 = true) → (a 46 = false ∨ a 52 = true) → (a 40 = false ∨ a 43 = false ∨ a 46 = true) → (a 10 = false ∨ a 40 = true) → (a 199 = false ∨ a 10 = true) → (a 297 = false ∨ a 30 = true) → (a 122 = false ∨ a 126 = true) → (a 288 = false ∨ a 28 = true) → (a 385 = false ∨ a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 278 = false ∨ a 385 = true ∨ a 414 = true ∨ a 361 = false) → (a 237 = false ∨ a 361 = true ∨ a 373 = false) → (a 394 = false ∨ a 373 = true ∨ a 385 = true ∨ a 246 = true ∨ a 75 = false ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 292 = false ∨ a 394 = true ∨ a 382 = false) → (a 27 = false ∨ a 394 = true ∨ a 385 = true ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false ∨ a 302 = true ∨ a 122 = false ∨ a 288 = true) → (a 280 = false ∨ a 27 = true) → (a 18 = false ∨ a 27 = true ∨ a 99 = false ∨ a 270 = true ∨ a 67 = true ∨ a 126 = false ∨ a 26 = false ∨ a 28 = true ∨ a 23 = true ∨ a 257 = true ∨ a 22 = false ∨ a 29 = false ∨ a 224 = true) → (a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true) → (a 266 = false ∨ a 379 = false ∨ a 385 = true) → (a 270 = false ∨ a 382 = true ∨ a 413 = false ∨ a 379 = true) → (a 380 = true ∨ a 266 = false ∨ a 270 = false ∨ a 394 = true ∨ a 373 = true ∨ a 414 = true ∨ a 292 = false ∨ a 253 = false ∨ a 278 = false ∨ a 237 = false ∨ a 256 = false ∨ a 245 = false) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 292 = false ∨ a 393 = false ∨ a 381 = true) → (a 411 = false ∨ a 368 = true) → (a 245 = false ∨ a 365 = false ∨ a 368 = true) → (a 253 = false ∨ a 369 = false ∨ a 368 = true ∨ a 393 = true) → (a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true) → (a 256 = false ∨ a 371 = true ∨ a 365 = true) → (a 245 = false ∨ a 366 = false ∨ a 369 = true) → (a 245 = false ∨ a 367 = false ∨ a 370 = true) → (a 256 = false ∨ a 372 = true ∨ a 371 = false ∨ a 366 = true) → (a 256 = false ∨ a 373 = true ∨ a 412 = false ∨ a 367 = true) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4165 (a : Nat → Bool) : (a 25 = true ∨ a 122 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 224 = false ∨ a 31 = true) → (a 46 = false ∨ a 52 = true) → (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 40 = false ∨ a 43 = false ∨ a 46 = true) → (a 10 = false ∨ a 40 = true) → (a 179 = false ∨ a 6 = true) → (a 260 = false ∨ a 23 = true) → (a 298 = false ∨ a 30 = true) → (a 116 = false ∨ a 245 = true ∨ a 246 = true ∨ a 20 = false) → (a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true) → (a 245 = false ∨ a 293 = false) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true) → (a 272 = false ∨ a 253 = false) → (a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true) → (a 414 = true ∨ a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 414 = false ∨ a 383 = true) → (a 10 = true ∨ a 278 = false ∨ a 38 = true ∨ a 237 = false ∨ a 256 = false ∨ a 30 = true ∨ a 245 = false ∨ a 21 = false ∨ a 65 = true ∨ a 26 = false ∨ a 67 = true ∨ a 62 = true ∨ a 28 = true ∨ a 413 = true ∨ a 414 = false ∨ a 224 = true) → (a 237 = false ∨ a 371 = false ∨ a 383 = false) → (a 413 = false ∨ a 380 = true) → (a 256 = false ∨ a 371 = true ∨ a 365 = true) → (a 292 = false ∨ a 392 = true ∨ a 380 = false) → (a 245 = false ∨ a 365 = false ∨ a 368 = true) → (a 253 = false ∨ a 368 = false ∨ a 392 = false) → (a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4166 (a : Nat → Bool) : (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 293 = false ∨ a 392 = true ∨ a 368 = false) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 293 = false ∨ a 393 = true ∨ a 369 = false) → (a 250 = false ∨ a 369 = true ∨ a 368 = true ∨ a 366 = false) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 412 = false ∨ a 372 = true) → (a 411 = false ∨ a 368 = true) → (a 280 = false ∨ a 238 = false) → (a 292 = false ∨ a 293 = false) → (a 266 = false ∨ a 238 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 414 = false ∨ a 383 = true) → (a 270 = false ∨ a 272 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 293 = false ∨ a 394 = true ∨ a 370 = false) → (a 272 = false ∨ a 382 = true ∨ a 413 = false ∨ a 394 = true) → (a 250 = false ∨ a 370 = true ∨ a 411 = true ∨ a 367 = false) → (a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 280 = true ∨ a 270 = true ∨ a 292 = true ∨ a 26 = false ∨ a 25 = false ∨ a 287 = true) → (a 246 = false ∨ a 367 = true ∨ a 373 = false) → (a 238 = false ∨ a 361 = true ∨ a 385 = false) → (a 257 = false ∨ a 373 = true ∨ a 412 = true ∨ a 361 = false) → (a 394 = true ∨ a 413 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4167 (a : Nat → Bool) : (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 293 = false ∨ a 392 = true ∨ a 368 = false) → (a 411 = false ∨ a 368 = true) → (a 280 = false ∨ a 238 = false) → (a 292 = false ∨ a 293 = false) → (a 266 = false ∨ a 238 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 414 = false ∨ a 383 = true) → (a 270 = false ∨ a 272 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 413 = false ∨ a 381 = true) → (a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false) → (a 293 = false ∨ a 393 = true ∨ a 369 = false) → (a 250 = false ∨ a 369 = true ∨ a 368 = true ∨ a 366 = false) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 412 = false ∨ a 372 = true) → (a 394 = true ∨ a 413 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 293 = false ∨ a 394 = false ∨ a 370 = true) → (a 272 = false ∨ a 382 = false ∨ a 413 = false ∨ a 394 = false) → (a 250 = false ∨ a 370 = false ∨ a 411 = true ∨ a 367 = true) → (a 246 = false ∨ a 367 = false ∨ a 373 = true) → (a 257 = false ∨ a 373 = false ∨ a 412 = true ∨ a 361 = true) → (a 238 = false ∨ a 361 = false ∨ a 385 = true) → (a 265 = false ∨ a 385 = false ∨ a 382 = true ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true) → (a 413 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4168 (a : Nat → Bool) : (a 280 = false ∨ a 238 = false) → (a 292 = false ∨ a 293 = false) → (a 266 = false ∨ a 238 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 238 = false ∨ a 359 = false ∨ a 383 = true) → (a 257 = false ∨ a 371 = true ∨ a 359 = true) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 293 = false ∨ a 392 = true ∨ a 368 = false) → (a 413 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 272 = false ∨ a 381 = true ∨ a 380 = false ∨ a 393 = true) → (a 293 = false ∨ a 393 = false ∨ a 369 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = true ∨ a 366 = true) → (a 246 = false ∨ a 366 = false ∨ a 372 = true) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 411 = false ∨ a 368 = true) → (a 414 = false ∨ a 383 = true) → (a 270 = false ∨ a 272 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 293 = false ∨ a 394 = false ∨ a 370 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 250 = false ∨ a 370 = false ∨ a 411 = true ∨ a 367 = true) → (a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 280 = true ∨ a 270 = true ∨ a 292 = true ∨ a 26 = false ∨ a 25 = false ∨ a 287 = true) → (a 246 = false ∨ a 367 = false ∨ a 373 = true) → (a 238 = false ∨ a 361 = true ∨ a 385 = false) → (a 257 = false ∨ a 373 = false ∨ a 412 = false ∨ a 361 = false) → (a 394 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4169 (a : Nat → Bool) : (a 266 = false ∨ a 238 = false) → (a 280 = false ∨ a 238 = false) → (a 270 = false ∨ a 272 = false) → (a 292 = false ∨ a 293 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 122 = false ∨ a 292 = true ∨ a 280 = true ∨ a 266 = true ∨ a 380 = false ∨ a 383 = false) → (a 272 = false ∨ a 380 = false ∨ a 392 = false) → (a 414 = false ∨ a 383 = true) → (a 238 = false ∨ a 359 = false ∨ a 383 = true) → (a 293 = false ∨ a 392 = true ∨ a 368 = false) → (a 257 = false ∨ a 371 = true ∨ a 359 = true) → (a 411 = false ∨ a 368 = true) → (a 413 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 380 = false ∨ a 381 = false ∨ a 413 = true) → (a 272 = false ∨ a 381 = true ∨ a 380 = false ∨ a 393 = true) → (a 293 = false ∨ a 393 = false ∨ a 369 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = true ∨ a 366 = true) → (a 246 = false ∨ a 366 = false ∨ a 372 = true) → (a 371 = false ∨ a 372 = false ∨ a 412 = true) → (a 394 = false ∨ a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 293 = false ∨ a 394 = true ∨ a 370 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 250 = false ∨ a 370 = true ∨ a 411 = true ∨ a 367 = false) → (a 246 = false ∨ a 367 = true ∨ a 373 = false) → (a 257 = false ∨ a 373 = true ∨ a 412 = false ∨ a 361 = true) → (a 238 = false ∨ a 361 = false ∨ a 385 = true) → (a 265 = false ∨ a 385 = false ∨ a 382 = true ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true) → (a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4170 (a : Nat → Bool) : (a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 413 = false ∨ a 380 = true) → (a 280 = false ∨ a 238 = false) → (a 270 = false ∨ a 272 = false) → (a 292 = false ∨ a 293 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 293 = false ∨ a 394 = true ∨ a 370 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 250 = false ∨ a 370 = true ∨ a 411 = false ∨ a 367 = true) → (a 246 = false ∨ a 367 = false ∨ a 373 = true) → (a 257 = false ∨ a 373 = false ∨ a 412 = true ∨ a 361 = true) → (a 238 = false ∨ a 361 = false ∨ a 385 = true) → (a 265 = false ∨ a 385 = false ∨ a 382 = true ∨ a 414 = true ∨ a 270 = true ∨ a 287 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 281 = false ∨ a 27 = true) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true) → (a 394 = true ∨ a 411 = false ∨ a 414 = true ∨ a 412 = true ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4171 (a : Nat → Bool) : (a 257 = false ∨ a 371 = true ∨ a 359 = true) → (a 238 = false ∨ a 359 = false ∨ a 383 = true) → (a 412 = false ∨ a 371 = true) → (a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 272 = false ∨ a 380 = true ∨ a 392 = true) → (a 293 = false ∨ a 392 = false ∨ a 368 = true) → (a 413 = false ∨ a 380 = true) → (a 280 = false ∨ a 238 = false) → (a 270 = false ∨ a 272 = false) → (a 292 = false ∨ a 293 = false) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 383 = false ∨ a 384 = false ∨ a 414 = true) → (a 238 = false ∨ a 360 = false ∨ a 384 = true) → (a 257 = false ∨ a 372 = false ∨ a 371 = true ∨ a 360 = true) → (a 246 = false ∨ a 366 = false ∨ a 372 = true) → (a 250 = false ∨ a 369 = true ∨ a 368 = false ∨ a 366 = true) → (a 368 = false ∨ a 369 = false ∨ a 411 = true) → (a 394 = true ∨ a 411 = false ∨ a 414 = true ∨ a 412 = true ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 293 = false ∨ a 394 = false ∨ a 370 = true) → (a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false) → (a 250 = false ∨ a 370 = false ∨ a 411 = false ∨ a 367 = false) → (a 385 = true ∨ a 382 = false ∨ a 414 = true ∨ a 280 = true ∨ a 270 = true ∨ a 292 = true ∨ a 26 = false ∨ a 25 = false ∨ a 287 = true) → (a 246 = false ∨ a 367 = true ∨ a 373 = false) → (a 238 = false ∨ a 361 = true ∨ a 385 = false) → (a 257 = false ∨ a 373 = true ∨ a 412 = true ∨ a 361 = false) → (a 414 = true ∨ a 371 = true ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) := by
  intros
  grind
private theorem step4172 (a : Nat → Bool) : (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 25 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 298 = false ∨ a 30 = true) → (a 288 = false ∨ a 28 = true) → (a 287 = false ∨ a 28 = true) → (a 285 = false ∨ a 28 = true) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 58 = true ∨ a 61 = false) → (a 12 = true ∨ a 43 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 29 = false ∨ a 64 = false ∨ a 118 = true ∨ a 51 = false ∨ a 26 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 214 = false ∨ a 13 = true) → (a 116 = true ∨ a 118 = false) → (a 21 = true ∨ a 116 = false) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 301 = false ∨ a 31 = true) → (a 246 = true ∨ a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 245 = false ∨ a 246 = false) → (a 246 = false ∨ a 237 = false) → (a 246 = false ∨ a 250 = true ∨ a 288 = true) → (a 116 = false ∨ a 293 = true ∨ a 245 = true) → (a 18 = false ∨ a 22 = false ∨ a 237 = true ∨ a 257 = true) → (a 250 = false ∨ a 253 = false) → (a 292 = false ∨ a 293 = false) → (a 257 = false ∨ a 278 = false) → (a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true) → (a 18 = false ∨ a 26 = false ∨ a 238 = true ∨ a 278 = true) → (a 280 = false ∨ a 238 = false) → (a 380 = false ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 413 = false ∨ a 380 = true) → (a 272 = false ∨ a 380 = true ∨ a 392 = true) → (a 293 = false ∨ a 392 = false ∨ a 368 = true) → (a 116 = false ∨ a 237 = true ∨ a 298 = true ∨ a 368 = false ∨ a 371 = false) → (a 412 = false ∨ a 371 = true) → (a 414 = true ∨ a 371 = true ∨ a 238 = false ∨ a 272 = false ∨ a 257 = false ∨ a 293 = false ∨ a 250 = false ∨ a 246 = false ∨ a 122 = false ∨ a 287 = true) → (a 414 = false ∨ a 384 = true) → (a 265 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 287 = true ∨ a 413 = true ∨ a 414 = false) → (a 238 = false ∨ a 360 = true ∨ a 384 = false) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 257 = false ∨ a 372 = true ∨ a 371 = true ∨ a 360 = false) → (a 281 = false ∨ a 27 = true) → (a 246 = false ∨ a 366 = true ∨ a 372 = false) → (a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true) → (a 250 = false ∨ a 369 = false ∨ a 368 = false ∨ a 366 = false) → (a 394 = false ∨ a 275 = false ∨ a 281 = false ∨ a 272 = false ∨ a 238 = false ∨ a 293 = false ∨ a 257 = false ∨ a 250 = false ∨ a 246 = false ∨ a 413 = true ∨ a 414 = false) → (a 411 = false ∨ a 369 = true) → (a 293 = false ∨ a 394 = true ∨ a 370 = false) → (a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true) → (a 250 = false ∨ a 370 = true ∨ a 411 = true ∨ a 367 = false) → (a 281 = false ∨ a 388 = false ∨ a 382 = true) → (a 246 = false ∨ a 367 = true ∨ a 373 = false) → (a 275 = false ∨ a 385 = true ∨ a 414 = false ∨ a 388 = true) → (a 257 = false ∨ a 373 = true ∨ a 412 = true ∨ a 361 = false) → (a 238 = false ∨ a 361 = true ∨ a 385 = false) → (a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4173 (a : Nat → Bool) : (a 15 = true ∨ a 122 = false ∨ a 28 = true) → (a 6 = false ∨ a 15 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 289 = false ∨ a 28 = true) → (a 52 = true ∨ a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 52 = false ∨ a 14 = false ∨ a 38 = true) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 216 = false ∨ a 14 = true) → (a 43 = true ∨ a 46 = false) → (a 12 = true ∨ a 43 = false) → (a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false) → (a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 289 = true) → (a 210 = false ∨ a 13 = true) → (a 29 = false ∨ a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4174 (a : Nat → Bool) : (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 25 = true ∨ a 122 = false) → (a 26 = true ∨ a 122 = false) → (a 65 = false ∨ a 25 = false ∨ a 26 = false) → (a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false) → (a 23 = false ∨ a 122 = false ∨ a 28 = true) → (a 29 = false ∨ a 122 = false ∨ a 28 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 66 = true ∨ a 62 = true ∨ a 20 = false ∨ a 22 = false ∨ a 65 = true ∨ a 26 = false) → (a 61 = true ∨ a 69 = true) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 58 = true ∨ a 61 = false) → (a 122 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4175 (a : Nat → Bool) : (a 224 = false ∨ a 15 = true) → (a 224 = false ∨ a 31 = true) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 224 = false ∨ a 99 = false) := by
  intros
  grind
private theorem step4176 (a : Nat → Bool) : (a 28 = true ∨ a 124 = false) → (a 122 = false ∨ a 28 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 126 = true ∨ a 132 = false) → (a 108 = true ∨ a 132 = true) → (a 102 = true ∨ a 108 = false) → (a 100 = true ∨ a 102 = false) → (a 13 = true ∨ a 100 = false) → (a 14 = true ∨ a 100 = false) → (a 15 = false ∨ a 14 = false ∨ a 13 = false) → (a 15 = false ∨ a 28 = true) := by
  intros
  grind
private theorem step4177 (a : Nat → Bool) : (a 15 = false ∨ a 28 = true) → (a 15 = true ∨ a 43 = false) → (a 43 = true ∨ a 46 = false) → (a 28 = true ∨ a 124 = false) → (a 122 = false ∨ a 28 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 224 = false ∨ a 99 = false) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 121 = true ∨ a 123 = true) → (a 122 = true ∨ a 123 = true ∨ a 126 = false) → (a 118 = true ∨ a 126 = true) → (a 126 = true ∨ a 132 = false) → (a 116 = true ∨ a 118 = false) → (a 108 = true ∨ a 132 = true) → (a 21 = true ∨ a 116 = false) → (a 102 = true ∨ a 108 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 123 = true ∨ a 122 = true ∨ a 21 = false ∨ a 29 = false ∨ a 30 = false) → (a 100 = true ∨ a 102 = false) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) → (a 30 = true ∨ a 67 = false) → (a 13 = true ∨ a 100 = false) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false) → (a 6 = true ∨ a 34 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 34 = true ∨ a 38 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 52 = true ∨ a 75 = true) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 123 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4178 (a : Nat → Bool) : (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 28 = true ∨ a 124 = false) → (a 122 = false ∨ a 28 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 224 = false ∨ a 99 = false) → (a 123 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 179 = false ∨ a 6 = true) → (a 67 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 260 = false ∨ a 23 = true) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 288 = false ∨ a 28 = true) → (a 21 = true ∨ a 116 = false) → (a 245 = false ∨ a 21 = true) → (a 250 = false ∨ a 21 = true) → (a 116 = true ∨ a 118 = false) → (a 246 = false ∨ a 250 = true ∨ a 288 = true) → (a 118 = true ∨ a 26 = false ∨ a 67 = true ∨ a 246 = true ∨ a 179 = true ∨ a 20 = false ∨ a 62 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) → (a 26 = true ∨ a 67 = true ∨ a 179 = true ∨ a 246 = true ∨ a 245 = true ∨ a 260 = true ∨ a 18 = false ∨ a 28 = true) → (a 21 = true ∨ a 28 = true) := by
  intros
  grind
private theorem step4179 (a : Nat → Bool) : (a 28 = true ∨ a 124 = false) → (a 22 = true ∨ a 28 = true) → (a 22 = false ∨ a 18 = true ∨ a 28 = true) → (a 59 = false ∨ a 28 = true) → (a 59 = true ∨ a 62 = false) → (a 122 = false ∨ a 28 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 127 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 224 = false ∨ a 99 = false) → (a 28 = true ∨ a 29 = true ∨ a 224 = true) → (a 15 = false ∨ a 28 = true) → (a 15 = true ∨ a 43 = false) → (a 43 = true ∨ a 46 = false) → (a 123 = true ∨ a 28 = true) → (a 28 = true ∨ a 31 = true ∨ a 123 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 20 = true ∨ a 23 = true ∨ a 18 = false ∨ a 28 = true ∨ a 224 = true) → (a 67 = false ∨ a 20 = false ∨ a 18 = false ∨ a 28 = true) → (a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true) → (a 21 = true ∨ a 28 = true) → (a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false) → (a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false) → (a 13 = true ∨ a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 126 = true ∨ a 132 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 28 = true) := by
  intros
  grind
private theorem step4181 (a : Nat → Bool) : (a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 62 = true ∨ a 75 = false ∨ a 38 = true ∨ a 43 = true ∨ a 70 = true ∨ a 67 = true ∨ a 26 = false ∨ a 18 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 18 = false ∨ a 38 = true ∨ a 43 = true ∨ a 62 = true ∨ a 26 = false ∨ a 67 = true) := by
  intros
  grind
private theorem step4182 (a : Nat → Bool) : (a 28 = true) → (a 13 = true ∨ a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 28 = false ∨ a 29 = false ∨ a 30 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 25 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 21 = false) → (a 30 = true ∨ a 67 = false) → (a 25 = true ∨ a 122 = false) → (a 21 = true ∨ a 116 = false) → (a 67 = true ∨ a 71 = false) → (a 122 = true ∨ a 128 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 107 = true ∨ a 133 = true) → (a 121 = true ∨ a 127 = false) → (a 122 = true ∨ a 127 = false ∨ a 28 = false ∨ a 29 = false ∨ a 22 = true) → (a 101 = true ∨ a 107 = false) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 99 = true ∨ a 101 = false) → (a 23 = true ∨ a 59 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 59 = true ∨ a 62 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 43 = true ∨ a 46 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true) → (a 60 = true ∨ a 71 = true ∨ a 75 = false) → (a 18 = false ∨ a 38 = true ∨ a 43 = true ∨ a 62 = true ∨ a 26 = false ∨ a 67 = true) → (a 18 = true ∨ a 56 = false) → (a 31 = false ∨ a 70 = true ∨ a 29 = false ∨ a 56 = true ∨ a 22 = false ∨ a 28 = false) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 24 = true ∨ a 65 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 20 = false) → (a 29 = false ∨ a 13 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4183 (a : Nat → Bool) : (a 28 = true) → (a 69 = true ∨ a 56 = true) → (a 56 = true ∨ a 62 = false) → (a 29 = false ∨ a 13 = true ∨ a 31 = false) → (a 13 = true ∨ a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 26 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 66 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 60 = true ∨ a 70 = true) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 51 = true ∨ a 76 = true) → (a 122 = false ∨ a 24 = false ∨ a 28 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 10 = false) → (a 122 = true ∨ a 128 = false) → (a 10 = true ∨ a 40 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 115 = true ∨ a 117 = false) → (a 28 = false ∨ a 24 = false ∨ a 20 = false ∨ a 12 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 26 = false ∨ a 56 = true ∨ a 13 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4184 (a : Nat → Bool) : (a 28 = true) → (a 29 = false ∨ a 13 = true ∨ a 31 = false) → (a 293 = false ∨ a 29 = true) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 116 = true ∨ a 118 = false) → (a 13 = true ∨ a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 69 = true ∨ a 56 = true) → (a 26 = false ∨ a 56 = true ∨ a 13 = true ∨ a 31 = false) → (a 26 = true ∨ a 122 = false) → (a 122 = true ∨ a 128 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 115 = true ∨ a 117 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 15 = false ∨ a 99 = false ∨ a 31 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 14 = false ∨ a 30 = false ∨ a 132 = false ∨ a 122 = true ∨ a 28 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 66 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 15 = true ∨ a 52 = false ∨ a 24 = false ∨ a 27 = false) → (a 52 = true ∨ a 75 = true) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 23 = true ∨ a 59 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 56 = true ∨ a 13 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4185 (a : Nat → Bool) : (a 28 = true) → (a 56 = true ∨ a 13 = true ∨ a 31 = false) → (a 18 = true ∨ a 56 = false) → (a 29 = false ∨ a 13 = true ∨ a 31 = false) → (a 293 = false ∨ a 29 = true) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 116 = true ∨ a 118 = false) → (a 292 = false ∨ a 29 = true) → (a 291 = false ∨ a 29 = true) → (a 26 = true ∨ a 122 = false) → (a 275 = false ∨ a 26 = true) → (a 276 = false ∨ a 26 = true) → (a 278 = false ∨ a 26 = true) → (a 122 = true ∨ a 128 = false) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 237 = false ∨ a 257 = false) → (a 257 = false ∨ a 22 = true) → (a 107 = true ∨ a 133 = true) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 22 = false) → (a 101 = true ∨ a 107 = false) → (a 260 = false ∨ a 23 = true) → (a 298 = false ∨ a 30 = true) → (a 99 = true ∨ a 101 = false) → (a 224 = false ∨ a 99 = false) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 22 = false ∨ a 31 = false ∨ a 28 = false ∨ a 282 = true ∨ a 291 = true ∨ a 224 = true) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 282 = false ∨ a 276 = true ∨ a 275 = true ∨ a 287 = true ∨ a 292 = true) → (a 179 = false ∨ a 6 = true) → (a 287 = false ∨ a 288 = false) → (a 237 = true ∨ a 179 = true ∨ a 293 = true ∨ a 298 = true ∨ a 288 = true ∨ a 260 = true ∨ a 22 = false) → (a 26 = true ∨ a 13 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4186 (a : Nat → Bool) : (a 69 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 45 = true ∨ a 52 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 52 = true ∨ a 75 = true) → (a 34 = true ∨ a 38 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 6 = true ∨ a 34 = false) → (a 59 = true ∨ a 62 = false) → (a 6 = false ∨ a 23 = false) → (a 23 = true ∨ a 59 = false) → (a 45 = true ∨ a 69 = true) := by
  intros
  grind
private theorem step4187 (a : Nat → Bool) : (a 28 = true) → (a 29 = false ∨ a 13 = true ∨ a 31 = false) → (a 56 = true ∨ a 13 = true ∨ a 31 = false) → (a 18 = true ∨ a 56 = false) → (a 26 = true ∨ a 13 = true ∨ a 31 = false) → (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 26 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 64 = true ∨ a 66 = true) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 46 = false) → (a 45 = true ∨ a 69 = true) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 15 = true ∨ a 43 = false) → (a 6 = false ∨ a 15 = false) → (a 15 = false ∨ a 23 = false) → (a 6 = true ∨ a 34 = false) → (a 23 = true ∨ a 59 = false) → (a 34 = true ∨ a 38 = false) → (a 59 = true ∨ a 62 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 52 = true ∨ a 75 = true) → (a 13 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4188 (a : Nat → Bool) : (a 28 = true) → (a 23 = true ∨ a 59 = false) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 13 = true ∨ a 31 = false) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 221 = false ∨ a 15 = true) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 294 = false ∨ a 29 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 205 = false ∨ a 12 = true) → (a 29 = true ∨ a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 58 = true ∨ a 61 = false) → (a 28 = false ∨ a 30 = false ∨ a 20 = false ∨ a 12 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 65 = true ∨ a 75 = false ∨ a 23 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4189 (a : Nat → Bool) : (a 28 = true) → (a 13 = true ∨ a 31 = false) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 221 = false ∨ a 15 = true) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 294 = false ∨ a 29 = true) → (a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 294 = true) → (a 205 = false ∨ a 12 = true) → (a 65 = true ∨ a 75 = false ∨ a 23 = true ∨ a 31 = false) → (a 24 = true ∨ a 65 = false) → (a 28 = false ∨ a 24 = false ∨ a 20 = false ∨ a 12 = false) → (a 28 = false ∨ a 30 = false ∨ a 24 = false ∨ a 12 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 58 = true ∨ a 61 = false) → (a 66 = true ∨ a 70 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 75 = false ∨ a 23 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4190 (a : Nat → Bool) : (a 28 = true) → (a 13 = true ∨ a 31 = false) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 294 = false ∨ a 29 = true) → (a 13 = false ∨ a 99 = true) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 221 = false ∨ a 15 = true) → (a 100 = false ∨ a 294 = true ∨ a 28 = false) → (a 13 = false ∨ a 14 = false ∨ a 100 = true) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 287 = false ∨ a 289 = false) → (a 217 = false ∨ a 14 = true) → (a 15 = true ∨ a 43 = false) → (a 292 = false ∨ a 29 = true) → (a 291 = false ∨ a 29 = true) → (a 224 = false ∨ a 99 = false) → (a 263 = false ∨ a 23 = true) → (a 75 = false ∨ a 23 = true ∨ a 31 = false) → (a 52 = true ∨ a 75 = true) → (a 45 = true ∨ a 52 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 10 = true ∨ a 40 = false) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) → (a 275 = false ∨ a 279 = false) → (a 276 = false ∨ a 279 = false) → (a 279 = false ∨ a 26 = true) → (a 282 = false ∨ a 276 = true ∨ a 275 = true ∨ a 287 = true ∨ a 292 = true) → (a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 26 = false) → (a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true) → (a 295 = false ∨ a 30 = true) → (a 23 = true ∨ a 31 = false) := by
  intros
  grind
private theorem step4191 (a : Nat → Bool) : (a 28 = true) → (a 13 = true ∨ a 31 = false) → (a 13 = false ∨ a 99 = true) → (a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false) → (a 15 = false ∨ a 13 = false ∨ a 31 = false) → (a 29 = true ∨ a 67 = false) → (a 294 = false ∨ a 29 = true) → (a 15 = true ∨ a 43 = false) → (a 221 = false ∨ a 15 = true) → (a 100 = false ∨ a 294 = true ∨ a 28 = false) → (a 43 = true ∨ a 46 = false) → (a 100 = true ∨ a 102 = false) → (a 13 = false ∨ a 14 = false ∨ a 100 = true) → (a 102 = true ∨ a 108 = false) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 108 = true ∨ a 132 = true) → (a 288 = false ∨ a 289 = false) → (a 23 = true ∨ a 31 = false) → (a 6 = false ∨ a 23 = false) → (a 23 = false ∨ a 22 = false ∨ a 31 = false) → (a 23 = false ∨ a 21 = false ∨ a 31 = false) → (a 6 = true ∨ a 34 = false) → (a 256 = false ∨ a 22 = true) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 250 = false ∨ a 21 = true) → (a 34 = true ∨ a 38 = false) → (a 115 = true ∨ a 117 = false) → (a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 288 = true) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 117 = true ∨ a 128 = true ∨ a 132 = false) → (a 20 = true ∨ a 59 = false) → (a 52 = true ∨ a 75 = true) → (a 122 = true ∨ a 128 = false) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 25 = true ∨ a 122 = false) → (a 26 = true ∨ a 122 = false) → (a 122 = false ∨ a 24 = false ∨ a 28 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 27 = false ∨ a 26 = false ∨ a 25 = false ∨ a 31 = false) → (a 24 = true ∨ a 27 = true ∨ a 64 = false) → (a 31 = false) := by
  intros
  grind
private theorem step4192 (a : Nat → Bool) : (a 31 = false) → (a 31 = true ∨ a 124 = false) → (a 124 = false) := by
  intros
  grind
private theorem step4198 (a : Nat → Bool) : (a 31 = false) → (a 300 = false ∨ a 31 = true) → (a 300 = false) := by
  intros
  grind
private theorem step4200 (a : Nat → Bool) : (a 31 = false) → (a 302 = false ∨ a 31 = true) → (a 302 = false) := by
  intros
  grind
private theorem step4203 (a : Nat → Bool) : (a 124 = false) → (a 124 = true ∨ a 128 = false) → (a 128 = false) := by
  intros
  grind
private theorem step4206 (a : Nat → Bool) : (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 10 = false) → (a 65 = false ∨ a 26 = false ∨ a 10 = false) := by
  intros
  grind
private theorem step4207 (a : Nat → Bool) : (a 28 = true) → (a 30 = true ∨ a 67 = false) → (a 64 = true ∨ a 66 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 59 = true ∨ a 62 = false) → (a 20 = true ∨ a 59 = false) → (a 64 = true ∨ a 12 = false ∨ a 30 = true ∨ a 75 = false) := by
  intros
  grind
private theorem step4208 (a : Nat → Bool) : (a 28 = true) → (a 64 = true ∨ a 12 = false ∨ a 30 = true ∨ a 75 = false) → (a 30 = true ∨ a 67 = false) → (a 65 = false ∨ a 26 = false ∨ a 10 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 18 = true ∨ a 56 = false) → (a 69 = true ∨ a 56 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 20 = true ∨ a 59 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 26 = false ∨ a 12 = false ∨ a 10 = false ∨ a 30 = true ∨ a 75 = false) := by
  intros
  grind
private theorem step4209 (a : Nat → Bool) : (a 21 = true ∨ a 116 = false) → (a 22 = true ∨ a 116 = false) → (a 23 = false ∨ a 22 = false ∨ a 21 = false) → (a 116 = false ∨ a 23 = false) := by
  intros
  grind
private theorem step4210 (a : Nat → Bool) : (a 124 = false) → (a 28 = true) → (a 26 = true ∨ a 122 = false) → (a 124 = true ∨ a 28 = false ∨ a 29 = false ∨ a 118 = true ∨ a 26 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 294 = false ∨ a 29 = true) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 100 = false ∨ a 294 = true ∨ a 28 = false) → (a 108 = true ∨ a 132 = true) → (a 100 = true ∨ a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 26 = true ∨ a 118 = true) := by
  intros
  grind
private theorem step4211 (a : Nat → Bool) : (a 30 = true ∨ a 67 = false) → (a 116 = false ∨ a 23 = false) → (a 116 = true ∨ a 118 = false) → (a 26 = true ∨ a 118 = true) → (a 15 = false ∨ a 23 = false) → (a 15 = true ∨ a 43 = false) → (a 43 = true ∨ a 46 = false) → (a 6 = false ∨ a 23 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true) → (a 65 = false ∨ a 26 = false ∨ a 10 = false) → (a 26 = false ∨ a 12 = false ∨ a 10 = false ∨ a 30 = true ∨ a 75 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 42 = true ∨ a 45 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 45 = true ∨ a 69 = true) → (a 51 = true ∨ a 76 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 56 = true ∨ a 62 = false) → (a 18 = true ∨ a 56 = false) → (a 10 = false ∨ a 30 = true ∨ a 23 = false) := by
  intros
  grind
private theorem step4212 (a : Nat → Bool) : (a 128 = false) → (a 28 = true) → (a 124 = false) → (a 10 = false ∨ a 30 = true ∨ a 23 = false) → (a 197 = false ∨ a 10 = true) → (a 299 = false ∨ a 30 = true) → (a 116 = false ∨ a 23 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 15 = false ∨ a 23 = false) → (a 221 = false ∨ a 15 = true) → (a 220 = false ∨ a 15 = true) → (a 6 = false ∨ a 23 = false) → (a 178 = false ∨ a 6 = true) → (a 206 = false ∨ a 12 = true) → (a 289 = false ∨ a 12 = true) → (a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true) → (a 14 = true ∨ a 100 = false) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 13 = true ∨ a 14 = true ∨ a 99 = false) → (a 100 = true ∨ a 102 = false) → (a 294 = false ∨ a 29 = true) → (a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 13 = false) → (a 102 = true ∨ a 108 = false) → (a 25 = true ∨ a 122 = false) → (a 108 = true ∨ a 132 = true) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 12 = true ∨ a 30 = true ∨ a 23 = false) := by
  intros
  grind
private theorem step4213 (a : Nat → Bool) : (a 28 = true) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 12 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 24 = true ∨ a 65 = false) → (a 20 = true ∨ a 59 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 59 = true ∨ a 62 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 29 = false ∨ a 12 = false ∨ a 76 = false ∨ a 67 = true) := by
  intros
  grind
private theorem step4214 (a : Nat → Bool) : (a 116 = false ∨ a 23 = false) → (a 116 = true ∨ a 118 = false) → (a 26 = true ∨ a 118 = true) → (a 6 = false ∨ a 23 = false) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 15 = false ∨ a 23 = false) → (a 15 = true ∨ a 43 = false) → (a 30 = true ∨ a 67 = false) → (a 10 = false ∨ a 30 = true ∨ a 23 = false) → (a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 45 = true ∨ a 51 = false) → (a 45 = true ∨ a 69 = true) → (a 51 = true ∨ a 76 = true) → (a 12 = true ∨ a 30 = true ∨ a 23 = false) → (a 29 = false ∨ a 12 = false ∨ a 76 = false ∨ a 67 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 66 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 56 = true ∨ a 62 = false) → (a 18 = true ∨ a 56 = false) → (a 30 = true ∨ a 23 = false) := by
  intros
  grind
private theorem step4215 (a : Nat → Bool) : (a 128 = false) → (a 300 = false) → (a 28 = true) → (a 6 = false ∨ a 23 = false) → (a 15 = false ∨ a 23 = false) → (a 6 = true ∨ a 34 = false) → (a 15 = true ∨ a 43 = false) → (a 221 = false ∨ a 15 = true) → (a 34 = true ∨ a 38 = false) → (a 43 = true ∨ a 46 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 52 = true ∨ a 75 = true) → (a 116 = false ∨ a 23 = false) → (a 116 = true ∨ a 118 = false) → (a 118 = true ∨ a 128 = true ∨ a 133 = false) → (a 107 = true ∨ a 133 = true) → (a 101 = true ∨ a 107 = false) → (a 99 = true ∨ a 101 = false) → (a 26 = true ∨ a 118 = true) → (a 30 = true ∨ a 23 = false) → (a 28 = false ∨ a 29 = false ∨ a 30 = false) → (a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 14 = false) → (a 24 = false ∨ a 26 = false ∨ a 28 = false ∨ a 30 = false) → (a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 22 = false) → (a 29 = true ∨ a 67 = false) → (a 294 = false ∨ a 29 = true) → (a 219 = false ∨ a 14 = true) → (a 14 = true ∨ a 221 = true ∨ a 294 = true ∨ a 99 = false ∨ a 289 = true) → (a 24 = true ∨ a 65 = false) → (a 257 = false ∨ a 22 = true) → (a 258 = false ∨ a 22 = true) → (a 286 = false ∨ a 289 = false) → (a 289 = false ∨ a 12 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 30 = false ∨ a 300 = true ∨ a 286 = true ∨ a 277 = true ∨ a 258 = true ∨ a 219 = true) → (a 28 = false ∨ a 30 = false ∨ a 20 = false ∨ a 12 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 277 = false ∨ a 278 = false) → (a 20 = true ∨ a 59 = false) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 18 = true ∨ a 56 = false) → (a 23 = false) := by
  intros
  grind
private theorem step4216 (a : Nat → Bool) : (a 23 = false) → (a 23 = true ∨ a 59 = false) → (a 59 = false) := by
  intros
  grind
private theorem step4220 (a : Nat → Bool) : (a 23 = false) → (a 260 = false ∨ a 23 = true) → (a 260 = false) := by
  intros
  grind
private theorem step4221 (a : Nat → Bool) : (a 23 = false) → (a 261 = false ∨ a 23 = true) → (a 261 = false) := by
  intros
  grind
private theorem step4222 (a : Nat → Bool) : (a 59 = false) → (a 59 = true ∨ a 62 = false) → (a 62 = false) := by
  intros
  grind
private theorem step4223 (a : Nat → Bool) : (a 261 = false) → (a 124 = false) → (a 62 = false) → (a 28 = true) → (a 28 = false ∨ a 29 = false ∨ a 30 = false) → (a 29 = true ∨ a 67 = false) → (a 292 = false ∨ a 29 = true) → (a 293 = false ∨ a 29 = true) → (a 294 = false ∨ a 29 = true) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 100 = false ∨ a 294 = true ∨ a 28 = false) → (a 116 = true ∨ a 118 = false) → (a 100 = true ∨ a 102 = false) → (a 26 = true ∨ a 118 = true) → (a 102 = true ∨ a 108 = false) → (a 24 = false ∨ a 26 = false ∨ a 28 = false ∨ a 30 = false) → (a 108 = true ∨ a 132 = true) → (a 24 = true ∨ a 65 = false) → (a 265 = false ∨ a 24 = true) → (a 118 = true ∨ a 127 = true ∨ a 132 = false) → (a 245 = true ∨ a 124 = true ∨ a 28 = false ∨ a 132 = false ∨ a 293 = true ∨ a 30 = false ∨ a 261 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 245 = false ∨ a 20 = true) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 25 = true ∨ a 122 = false) → (a 28 = false ∨ a 30 = false ∨ a 20 = false ∨ a 12 = false) → (a 51 = true ∨ a 76 = true) → (a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 281 = false ∨ a 27 = true) → (a 10 = true ∨ a 40 = false) → (a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 10 = false) → (a 30 = false) := by
  intros
  grind
private theorem step4224 (a : Nat → Bool) : (a 30 = false) → (a 30 = true ∨ a 67 = false) → (a 67 = false) := by
  intros
  grind
private theorem step4231 (a : Nat → Bool) : (a 30 = false) → (a 298 = false ∨ a 30 = true) → (a 298 = false) := by
  intros
  grind
private theorem step4233 (a : Nat → Bool) : (a 67 = false) → (a 67 = true ∨ a 71 = false) → (a 71 = false) := by
  intros
  grind
private theorem step4237 (a : Nat → Bool) : (a 30 = false) → (a 28 = true) → (a 62 = false) → (a 293 = false ∨ a 29 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 66 = true ∨ a 70 = false) → (a 64 = true ∨ a 66 = true) → (a 116 = true ∨ a 118 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 26 = true ∨ a 118 = true) → (a 51 = true ∨ a 76 = true) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 10 = true ∨ a 40 = false) → (a 65 = false ∨ a 26 = false ∨ a 10 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 18 = true ∨ a 56 = false) → (a 69 = true ∨ a 56 = true) → (a 29 = true ∨ a 12 = true) := by
  intros
  grind
private theorem step4239 (a : Nat → Bool) : (a 59 = false) → (a 28 = true) → (a 23 = false) → (a 29 = true ∨ a 12 = true) → (a 56 = true ∨ a 59 = true ∨ a 61 = false) → (a 23 = true ∨ a 38 = true ∨ a 70 = true ∨ a 29 = false ∨ a 56 = true ∨ a 28 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 34 = true ∨ a 38 = false) → (a 52 = true ∨ a 75 = true) → (a 6 = true ∨ a 34 = false) → (a 45 = true ∨ a 52 = false) → (a 6 = false ∨ a 15 = false) → (a 42 = true ∨ a 45 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 56 = true ∨ a 70 = true ∨ a 12 = true) := by
  intros
  grind
private theorem step4240 (a : Nat → Bool) : (a 62 = false) → (a 67 = false) → (a 56 = true ∨ a 70 = true ∨ a 12 = true) → (a 18 = true ∨ a 56 = false) → (a 62 = true ∨ a 70 = true ∨ a 76 = false) → (a 51 = true ∨ a 76 = true) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 10 = true ∨ a 40 = false) → (a 6 = false ∨ a 15 = false) → (a 12 = true ∨ a 15 = true ∨ a 42 = false) → (a 42 = true ∨ a 45 = false) → (a 45 = true ∨ a 69 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 10 = false ∨ a 64 = false ∨ a 217 = true ∨ a 18 = false) → (a 278 = false ∨ a 26 = true) → (a 217 = false ∨ a 14 = true) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 6 = false ∨ a 14 = false ∨ a 22 = false) → (a 257 = false ∨ a 22 = true) → (a 6 = false ∨ a 70 = true ∨ a 12 = true) := by
  intros
  grind
private theorem step4241 (a : Nat → Bool) : (a 62 = false) → (a 67 = false) → (a 28 = true) → (a 29 = true ∨ a 12 = true) → (a 12 = true ∨ a 43 = false) → (a 43 = true ∨ a 46 = false) → (a 56 = true ∨ a 70 = true ∨ a 12 = true) → (a 18 = true ∨ a 56 = false) → (a 6 = false ∨ a 70 = true ∨ a 12 = true) → (a 6 = true ∨ a 34 = false) → (a 34 = true ∨ a 38 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 18 = false ∨ a 38 = true ∨ a 43 = true ∨ a 62 = true ∨ a 26 = false ∨ a 67 = true) → (a 52 = true ∨ a 75 = true) → (a 26 = true ∨ a 122 = false) → (a 278 = false ∨ a 26 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 25 = false ∨ a 29 = false ∨ a 122 = true ∨ a 28 = false) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 58 = true ∨ a 61 = false) → (a 26 = true ∨ a 25 = true ∨ a 58 = false ∨ a 64 = false ∨ a 29 = false ∨ a 22 = false ∨ a 28 = false) → (a 257 = false ∨ a 22 = true) → (a 70 = true ∨ a 12 = true) := by
  intros
  grind
private theorem step4242 (a : Nat → Bool) : (a 67 = false) → (a 28 = true) → (a 23 = false) → (a 302 = false) → (a 71 = false) → (a 29 = true ∨ a 12 = true) → (a 70 = true ∨ a 12 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 65 = false ∨ a 25 = false ∨ a 29 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 20 = false) → (a 271 = false ∨ a 25 = true) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true) → (a 58 = true ∨ a 61 = false) → (a 275 = false ∨ a 26 = true) → (a 61 = true ∨ a 71 = true ∨ a 76 = false) → (a 65 = false ∨ a 26 = false ∨ a 10 = false) → (a 51 = true ∨ a 76 = true) → (a 10 = true ∨ a 40 = false) → (a 12 = true ∨ a 40 = true ∨ a 51 = false) → (a 12 = true) := by
  intros
  grind
private theorem step4245 (a : Nat → Bool) : (a 28 = true) → (a 12 = true) → (a 124 = false) → (a 298 = false) → (a 260 = false) → (a 261 = false) → (a 122 = false ∨ a 24 = false ∨ a 28 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 12 = false) → (a 28 = false ∨ a 24 = false ∨ a 20 = false ∨ a 12 = false) → (a 122 = true ∨ a 124 = true ∨ a 127 = false) → (a 293 = false ∨ a 29 = true) → (a 245 = false ∨ a 20 = true) → (a 288 = false ∨ a 20 = true) → (a 117 = true ∨ a 127 = true) → (a 237 = true ∨ a 179 = true ∨ a 293 = true ∨ a 298 = true ∨ a 288 = true ∨ a 260 = true ∨ a 22 = false) → (a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 293 = true) → (a 115 = true ∨ a 117 = false) → (a 21 = true ∨ a 22 = true ∨ a 115 = false) → (a 24 = false ∨ a 179 = true ∨ a 237 = true) := by
  intros
  grind
private theorem step4246 (a : Nat → Bool) : (a 67 = false) → (a 28 = true) → (a 23 = false) → (a 30 = false) → (a 18 = true ∨ a 56 = false) → (a 69 = true ∨ a 56 = true) → (a 237 = false ∨ a 18 = true) → (a 6 = true ∨ a 34 = false) → (a 179 = false ∨ a 6 = true) → (a 34 = true ∨ a 38 = false) → (a 24 = false ∨ a 179 = true ∨ a 237 = true) → (a 24 = true ∨ a 65 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 23 = true ∨ a 38 = true ∨ a 70 = true ∨ a 29 = false ∨ a 56 = true ∨ a 28 = false) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 6 = true ∨ a 18 = true) := by
  intros
  grind
private theorem step4247 (a : Nat → Bool) : (a 67 = false) → (a 30 = false) → (a 12 = true) → (a 28 = true) → (a 23 = false) → (a 69 = true ∨ a 56 = true) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 60 = true ∨ a 70 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 65 = true ∨ a 56 = true) := by
  intros
  grind
private theorem step4248 (a : Nat → Bool) : (a 28 = true) → (a 12 = true) → (a 23 = false) → (a 71 = false) → (a 18 = true ∨ a 56 = false) → (a 6 = true ∨ a 18 = true) → (a 6 = false ∨ a 15 = false) → (a 65 = true ∨ a 56 = true) → (a 24 = true ∨ a 65 = false) → (a 27 = true ∨ a 65 = false) → (a 28 = false ∨ a 24 = false ∨ a 20 = false ∨ a 12 = false) → (a 15 = true ∨ a 52 = false ∨ a 24 = false ∨ a 27 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 52 = true ∨ a 75 = true) → (a 56 = true ∨ a 58 = true ∨ a 60 = false) → (a 60 = true ∨ a 71 = true ∨ a 75 = false) → (a 18 = true) := by
  intros
  grind
private theorem step4251 (a : Nat → Bool) : (a 18 = true) → (a 12 = true) → (a 28 = true) → (a 24 = true ∨ a 65 = false) → (a 65 = false ∨ a 26 = false ∨ a 18 = false) → (a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 12 = false) → (a 26 = true ∨ a 118 = true) → (a 293 = false ∨ a 29 = true) → (a 116 = true ∨ a 118 = false) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 65 = false) := by
  intros
  grind
private theorem step4252 (a : Nat → Bool) : (a 65 = false) → (a 67 = false) → (a 65 = true ∨ a 67 = true ∨ a 70 = false) → (a 70 = false) := by
  intros
  grind
private theorem step4256 (a : Nat → Bool) : (a 30 = false) → (a 28 = true) → (a 65 = false) → (a 62 = false) → (a 18 = true) → (a 293 = false ∨ a 29 = true) → (a 29 = true ∨ a 30 = true ∨ a 66 = false) → (a 116 = false ∨ a 28 = false ∨ a 293 = true) → (a 64 = true ∨ a 66 = true) → (a 65 = true ∨ a 66 = true ∨ a 69 = false) → (a 116 = true ∨ a 118 = false) → (a 45 = true ∨ a 69 = true) → (a 62 = true ∨ a 69 = true ∨ a 75 = false) → (a 26 = true ∨ a 118 = true) → (a 52 = true ∨ a 75 = true) → (a 10 = false ∨ a 64 = false ∨ a 26 = false ∨ a 18 = false) → (a 10 = true ∨ a 40 = false) → (a 40 = true ∨ a 46 = false) → (a 40 = true ∨ a 43 = true ∨ a 45 = false) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 15 = true ∨ a 43 = false) → (a 34 = true ∨ a 38 = false) → (a 6 = false ∨ a 15 = false) → (a 6 = true ∨ a 34 = false) → (a 29 = true) := by
  intros
  grind
private theorem step4259 (a : Nat → Bool) : (a 29 = true) → (a 28 = true) → (a 12 = true) → (a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false) → (a 20 = false) := by
  intros
  grind
private theorem step4260 (a : Nat → Bool) : (a 29 = true) → (a 28 = true) → (a 12 = true) → (a 12 = false ∨ a 13 = false ∨ a 28 = false ∨ a 29 = false) → (a 13 = false) := by
  intros
  grind
private theorem step4268 (a : Nat → Bool) : (a 20 = false) → (a 246 = false ∨ a 20 = true) → (a 246 = false) := by
  intros
  grind
private theorem step4273 (a : Nat → Bool) : (a 20 = false) → (a 23 = false) → (a 20 = true ∨ a 23 = true ∨ a 58 = false) → (a 58 = false) := by
  intros
  grind
private theorem step4274 (a : Nat → Bool) : (a 13 = false) → (a 13 = true ∨ a 100 = false) → (a 100 = false) := by
  intros
  grind
private theorem step4281 (a : Nat → Bool) : (a 58 = false) → (a 58 = true ∨ a 61 = false) → (a 61 = false) := by
  intros
  grind
private theorem step4282 (a : Nat → Bool) : (a 100 = false) → (a 100 = true ∨ a 102 = false) → (a 102 = false) := by
  intros
  grind
private theorem step4283 (a : Nat → Bool) : (a 61 = false) → (a 61 = true ∨ a 69 = true) → (a 69 = true) := by
  intros
  grind
private theorem step4284 (a : Nat → Bool) : (a 61 = false) → (a 70 = false) → (a 61 = true ∨ a 70 = true ∨ a 75 = false) → (a 75 = false) := by
  intros
  grind
private theorem step4285 (a : Nat → Bool) : (a 102 = false) → (a 102 = true ∨ a 108 = false) → (a 108 = false) := by
  intros
  grind
private theorem step4286 (a : Nat → Bool) : (a 69 = true) → (a 67 = false) → (a 64 = true ∨ a 67 = true ∨ a 69 = false) → (a 64 = true) := by
  intros
  grind
private theorem step4287 (a : Nat → Bool) : (a 75 = false) → (a 52 = true ∨ a 75 = true) → (a 52 = true) := by
  intros
  grind
private theorem step4288 (a : Nat → Bool) : (a 108 = false) → (a 108 = true ∨ a 132 = true) → (a 132 = true) := by
  intros
  grind
private theorem step4292 (a : Nat → Bool) : (a 132 = true) → (a 126 = true ∨ a 132 = false) → (a 126 = true) := by
  intros
  grind
private theorem step4294 (a : Nat → Bool) : (a 126 = true) → (a 124 = false) → (a 121 = true ∨ a 124 = true ∨ a 126 = false) → (a 121 = true) := by
  intros
  grind
private theorem step4296 (a : Nat → Bool) : (a 246 = false) → (a 260 = false) → (a 298 = false) → (a 52 = true) → (a 18 = true) → (a 6 = true ∨ a 34 = false) → (a 179 = false ∨ a 6 = true) → (a 34 = true ∨ a 38 = false) → (a 257 = false ∨ a 298 = true ∨ a 179 = true ∨ a 246 = true ∨ a 260 = true) → (a 52 = false ∨ a 14 = false ∨ a 38 = true) → (a 38 = true ∨ a 46 = true ∨ a 52 = false) → (a 18 = false ∨ a 278 = true ∨ a 257 = true) → (a 217 = false ∨ a 14 = true) → (a 40 = true ∨ a 46 = false) → (a 278 = false ∨ a 279 = false) → (a 217 = true ∨ a 10 = false ∨ a 279 = true) → (a 10 = true ∨ a 40 = false) → (a 6 = true) := by
  intros
  grind
private theorem step4299 (a : Nat → Bool) : (a 6 = true) → (a 6 = false ∨ a 15 = false) → (a 15 = false) := by
  intros
  grind
private theorem step4307 (a : Nat → Bool) : (a 15 = false) → (a 15 = true ∨ a 43 = false) → (a 43 = false) := by
  intros
  grind
private theorem step4312 (a : Nat → Bool) : (a 43 = false) → (a 18 = true) → (a 61 = false) → (a 64 = true) → (a 64 = false ∨ a 26 = false ∨ a 18 = false ∨ a 43 = true ∨ a 61 = true) → (a 26 = false) := by
  intros
  grind
private theorem step4314 (a : Nat → Bool) : (a 26 = false) → (a 26 = true ∨ a 122 = false) → (a 122 = false) := by
  intros
  grind
private theorem step4322 (a : Nat → Bool) : (a 26 = false) → (a 121 = true) → (a 25 = true ∨ a 26 = true ∨ a 121 = false) → (a 25 = true) := by
  intros
  grind
private theorem step4326 (a : Nat → Bool) : (a 25 = true) → (a 122 = false) → (a 28 = true) → (a 29 = true) → (a 25 = false ∨ a 29 = false ∨ a 122 = true ∨ a 28 = false) → (False) := by
  intros
  grind
theorem formula_unsat : problem.Unsat := by
  intro a
  cases e : problem.eval a with
  | false => rfl
  | true =>
    exfalso
    simp only [problem, CNF.eval, Array.all_append, Bool.and_eq_true] at e
    have c1 : a 0 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 0 (by decide +kernel)
      change CNF.Clause.eval a [(0,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2 : a 1 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 1 (by decide +kernel)
      change CNF.Clause.eval a [(1,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3 : a 3 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 2 (by decide +kernel)
      change CNF.Clause.eval a [(3,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c4 : a 7 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 3 (by decide +kernel)
      change CNF.Clause.eval a [(7,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c10 : a 0 = false ∨ a 3 = false ∨ a 33 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 9 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(3,false),(33,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c11 : a 5 = true ∨ a 6 = true ∨ a 34 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 10 (by decide +kernel)
      change CNF.Clause.eval a [(5,true),(6,true),(34,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c13 : a 5 = true ∨ a 35 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 12 (by decide +kernel)
      change CNF.Clause.eval a [(5,true),(35,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c28 : a 33 = false ∨ a 37 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 27 (by decide +kernel)
      change CNF.Clause.eval a [(33,false),(37,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c29 : a 34 = true ∨ a 38 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 28 (by decide +kernel)
      change CNF.Clause.eval a [(34,true),(38,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c31 : a 35 = true ∨ a 39 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 30 (by decide +kernel)
      change CNF.Clause.eval a [(35,true),(39,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c33 : a 9 = true ∨ a 10 = true ∨ a 40 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 32 (by decide +kernel)
      change CNF.Clause.eval a [(9,true),(10,true),(40,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c34 : a 10 = false ∨ a 40 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 33 (by decide +kernel)
      change CNF.Clause.eval a [(10,false),(40,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c35 : a 9 = true ∨ a 41 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 34 (by decide +kernel)
      change CNF.Clause.eval a [(9,true),(41,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c39 : a 12 = true ∨ a 15 = true ∨ a 42 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1) 38 (by decide +kernel)
      change CNF.Clause.eval a [(12,true),(15,true),(42,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c41 : a 12 = true ∨ a 43 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(12,true),(43,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c43 : a 15 = true ∨ a 43 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(15,true),(43,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c45 : a 40 = true ∨ a 42 = true ∨ a 44 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(40,true),(42,true),(44,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c47 : a 40 = true ∨ a 43 = true ∨ a 45 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(40,true),(43,true),(45,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c49 : a 40 = true ∨ a 46 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(40,true),(46,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c51 : a 41 = true ∨ a 42 = true ∨ a 45 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(41,true),(42,true),(45,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c53 : a 41 = true ∨ a 43 = true ∨ a 46 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(41,true),(43,true),(46,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c54 : a 40 = false ∨ a 43 = false ∨ a 46 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(40,false),(43,false),(46,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c55 : a 41 = true ∨ a 47 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(41,true),(47,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c83 : a 38 = true ∨ a 45 = true ∨ a 51 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(38,true),(45,true),(51,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c85 : a 38 = true ∨ a 46 = true ∨ a 52 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(38,true),(46,true),(52,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c86 : a 37 = false ∨ a 46 = false ∨ a 52 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(37,false),(46,false),(52,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c87 : a 38 = true ∨ a 47 = true ∨ a 53 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(38,true),(47,true),(53,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c91 : a 39 = true ∨ a 44 = true ∨ a 51 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(39,true),(44,true),(51,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c93 : a 39 = true ∨ a 45 = true ∨ a 52 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(39,true),(45,true),(52,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c95 : a 39 = true ∨ a 46 = true ∨ a 53 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(39,true),(46,true),(53,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c109 : a 17 = true ∨ a 18 = true ∨ a 56 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(17,true),(18,true),(56,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c111 : a 17 = true ∨ a 57 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(17,true),(57,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c115 : a 20 = true ∨ a 23 = true ∨ a 58 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(20,true),(23,true),(58,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c117 : a 20 = true ∨ a 59 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(20,true),(59,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c118 : a 20 = false ∨ a 58 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(20,false),(58,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c119 : a 23 = true ∨ a 59 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(23,true),(59,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c121 : a 56 = true ∨ a 58 = true ∨ a 60 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(56,true),(58,true),(60,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c123 : a 56 = true ∨ a 59 = true ∨ a 61 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(56,true),(59,true),(61,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c125 : a 56 = true ∨ a 62 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(56,true),(62,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c127 : a 57 = true ∨ a 58 = true ∨ a 61 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(57,true),(58,true),(61,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c129 : a 57 = true ∨ a 59 = true ∨ a 62 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(57,true),(59,true),(62,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c131 : a 57 = true ∨ a 63 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(57,true),(63,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c137 : a 24 = true ∨ a 27 = true ∨ a 64 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(24,true),(27,true),(64,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c138 : a 27 = false ∨ a 64 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(27,false),(64,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c139 : a 24 = true ∨ a 65 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(24,true),(65,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c140 : a 24 = false ∨ a 64 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(64,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c141 : a 27 = true ∨ a 65 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(27,true),(65,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c143 : a 29 = true ∨ a 30 = true ∨ a 66 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(29,true),(30,true),(66,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c145 : a 29 = true ∨ a 67 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(29,true),(67,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c147 : a 30 = true ∨ a 67 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(30,true),(67,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c148 : a 29 = false ∨ a 30 = false ∨ a 67 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(30,false),(67,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c149 : a 64 = true ∨ a 66 = true ∨ a 68 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(64,true),(66,true),(68,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c151 : a 64 = true ∨ a 67 = true ∨ a 69 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(64,true),(67,true),(69,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c153 : a 64 = true ∨ a 70 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(64,true),(70,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c155 : a 65 = true ∨ a 66 = true ∨ a 69 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(65,true),(66,true),(69,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c157 : a 65 = true ∨ a 67 = true ∨ a 70 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(65,true),(67,true),(70,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c161 : a 66 = true ∨ a 70 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(66,true),(70,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c163 : a 67 = true ∨ a 71 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(67,true),(71,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c169 : a 60 = true ∨ a 70 = true ∨ a 74 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(60,true),(70,true),(74,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c171 : a 60 = true ∨ a 71 = true ∨ a 75 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(60,true),(71,true),(75,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c177 : a 61 = true ∨ a 69 = true ∨ a 74 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(61,true),(69,true),(74,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c179 : a 61 = true ∨ a 70 = true ∨ a 75 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(61,true),(70,true),(75,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c181 : a 61 = true ∨ a 71 = true ∨ a 76 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(61,true),(71,true),(76,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c185 : a 62 = true ∨ a 68 = true ∨ a 74 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(62,true),(68,true),(74,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c187 : a 62 = true ∨ a 69 = true ∨ a 75 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(62,true),(69,true),(75,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c189 : a 62 = true ∨ a 70 = true ∨ a 76 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(62,true),(70,true),(76,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c195 : a 63 = true ∨ a 68 = true ∨ a 75 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(63,true),(68,true),(75,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c197 : a 63 = true ∨ a 69 = true ∨ a 76 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(63,true),(69,true),(76,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c271 : a 51 = true ∨ a 76 = true ∨ a 87 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(51,true),(76,true),(87,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c282 : a 52 = true ∨ a 75 = true ∨ a 87 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(52,true),(75,true),(87,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c291 : a 53 = true ∨ a 74 = true ∨ a 87 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(53,true),(74,true),(87,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c310 : a 87 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(87,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c315 : a 1 = false ∨ a 89 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(1,false),(89,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c316 : a 2 = true ∨ a 90 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(2,true),(90,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c319 : a 7 = false ∨ a 91 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(91,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c320 : a 4 = true ∨ a 92 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(4,true),(92,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c331 : a 89 = false ∨ a 91 = false ∨ a 94 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(89,false),(91,false),(94,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c332 : a 90 = true ∨ a 92 = true ∨ a 95 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(90,true),(92,true),(95,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c340 : a 8 = true ∨ a 11 = true ∨ a 97 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(8,true),(11,true),(97,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c346 : a 13 = true ∨ a 14 = true ∨ a 99 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(13,true),(14,true),(99,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c347 : a 14 = false ∨ a 99 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(99,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c348 : a 13 = true ∨ a 100 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(13,true),(100,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c349 : a 13 = false ∨ a 99 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(13,false),(99,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c350 : a 14 = true ∨ a 100 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(14,true),(100,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c351 : a 13 = false ∨ a 14 = false ∨ a 100 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(13,false),(14,false),(100,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c352 : a 97 = true ∨ a 99 = true ∨ a 101 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(97,true),(99,true),(101,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c354 : a 97 = true ∨ a 100 = true ∨ a 102 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(97,true),(100,true),(102,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c355 : a 100 = false ∨ a 102 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(100,false),(102,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c356 : a 97 = true ∨ a 103 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(97,true),(103,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c388 : a 95 = true ∨ a 101 = true ∨ a 107 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(95,true),(101,true),(107,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c390 : a 95 = true ∨ a 102 = true ∨ a 108 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(95,true),(102,true),(108,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c391 : a 94 = false ∨ a 102 = false ∨ a 108 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(94,false),(102,false),(108,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c392 : a 95 = true ∨ a 103 = true ∨ a 109 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(95,true),(103,true),(109,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c416 : a 16 = true ∨ a 19 = true ∨ a 113 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(16,true),(19,true),(113,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c422 : a 21 = true ∨ a 22 = true ∨ a 115 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(21,true),(22,true),(115,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c424 : a 21 = true ∨ a 116 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(21,true),(116,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c426 : a 22 = true ∨ a 116 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(22,true),(116,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c427 : a 21 = false ∨ a 22 = false ∨ a 116 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(21,false),(22,false),(116,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c428 : a 113 = true ∨ a 115 = true ∨ a 117 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(113,true),(115,true),(117,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c430 : a 113 = true ∨ a 116 = true ∨ a 118 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(113,true),(116,true),(118,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c431 : a 116 = false ∨ a 118 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(116,false),(118,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c432 : a 113 = true ∨ a 119 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(113,true),(119,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c444 : a 25 = true ∨ a 26 = true ∨ a 121 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(25,true),(26,true),(121,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c446 : a 25 = true ∨ a 122 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(25,true),(122,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c448 : a 26 = true ∨ a 122 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(26,true),(122,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c449 : a 25 = false ∨ a 26 = false ∨ a 122 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(26,false),(122,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c450 : a 28 = true ∨ a 31 = true ∨ a 123 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(28,true),(31,true),(123,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c451 : a 31 = false ∨ a 123 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(31,false),(123,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c452 : a 28 = true ∨ a 124 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(28,true),(124,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c454 : a 31 = true ∨ a 124 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(31,true),(124,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c456 : a 121 = true ∨ a 123 = true ∨ a 125 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(121,true),(123,true),(125,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c458 : a 121 = true ∨ a 124 = true ∨ a 126 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(121,true),(124,true),(126,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c460 : a 121 = true ∨ a 127 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(121,true),(127,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c462 : a 122 = true ∨ a 123 = true ∨ a 126 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(122,true),(123,true),(126,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c464 : a 122 = true ∨ a 124 = true ∨ a 127 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(122,true),(124,true),(127,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c466 : a 122 = true ∨ a 128 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(122,true),(128,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c467 : a 122 = false ∨ a 126 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(122,false),(126,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c468 : a 123 = true ∨ a 127 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(123,true),(127,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c470 : a 124 = true ∨ a 128 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(124,true),(128,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c476 : a 117 = true ∨ a 127 = true ∨ a 131 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(117,true),(127,true),(131,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c478 : a 117 = true ∨ a 128 = true ∨ a 132 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(117,true),(128,true),(132,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c484 : a 118 = true ∨ a 126 = true ∨ a 131 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(118,true),(126,true),(131,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c486 : a 118 = true ∨ a 127 = true ∨ a 132 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(118,true),(127,true),(132,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c488 : a 118 = true ∨ a 128 = true ∨ a 133 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(118,true),(128,true),(133,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c492 : a 119 = true ∨ a 125 = true ∨ a 131 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(119,true),(125,true),(131,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c494 : a 119 = true ∨ a 126 = true ∨ a 132 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(119,true),(126,true),(132,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c495 : a 118 = false ∨ a 126 = false ∨ a 132 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(118,false),(126,false),(132,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c496 : a 119 = true ∨ a 127 = true ∨ a 133 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(119,true),(127,true),(133,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c560 : a 107 = true ∨ a 133 = true ∨ a 143 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(107,true),(133,true),(143,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c571 : a 108 = true ∨ a 132 = true ∨ a 143 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(108,true),(132,true),(143,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c580 : a 109 = true ∨ a 131 = true ∨ a 143 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(109,true),(131,true),(143,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c583 : a 108 = false ∨ a 132 = false ∨ a 144 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(108,false),(132,false),(144,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c600 : a 143 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(143,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c601 : a 144 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(144,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c612 : a 145 = false ∨ a 146 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(146,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c613 : a 145 = false ∨ a 147 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(147,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c614 : a 145 = false ∨ a 148 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(148,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c615 : a 145 = false ∨ a 149 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(149,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c622 : a 150 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(150,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c623 : a 156 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(156,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c624 : a 167 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(167,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c625 : a 188 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(188,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c626 : a 229 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(229,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c629 : a 0 = false ∨ a 1 = false ∨ a 145 = true ∨ a 150 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(1,false),(145,true),(150,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c633 : a 0 = false ∨ a 2 = false ∨ a 146 = true ∨ a 156 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(2,false),(146,true),(156,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c637 : a 0 = false ∨ a 4 = false ∨ a 147 = true ∨ a 167 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(4,false),(147,true),(167,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c641 : a 0 = false ∨ a 8 = false ∨ a 148 = true ∨ a 188 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(8,false),(148,true),(188,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c645 : a 0 = false ∨ a 16 = false ∨ a 149 = true ∨ a 229 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(0,false),(16,false),(149,true),(229,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c657 : a 145 = false ∨ a 161 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(161,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c658 : a 145 = false ∨ a 172 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(172,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c659 : a 145 = false ∨ a 193 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(193,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c660 : a 145 = false ∨ a 234 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(234,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c671 : a 151 = false ∨ a 152 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(152,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c672 : a 151 = false ∨ a 153 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(153,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c673 : a 151 = false ∨ a 154 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(154,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c682 : a 1 = false ∨ a 3 = false ∨ a 151 = true ∨ a 161 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(1,false),(3,false),(151,true),(161,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c686 : a 1 = false ∨ a 5 = false ∨ a 152 = true ∨ a 172 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(1,false),(5,false),(152,true),(172,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c690 : a 1 = false ∨ a 9 = false ∨ a 153 = true ∨ a 193 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(1,false),(9,false),(153,true),(193,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c694 : a 1 = false ∨ a 17 = false ∨ a 154 = true ∨ a 234 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(1,false),(17,false),(154,true),(234,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c737 : a 158 = false ∨ a 2 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(158,false),(2,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c741 : a 159 = false ∨ a 2 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(159,false),(2,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c759 : a 151 = false ∨ a 182 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(182,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c760 : a 151 = false ∨ a 203 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(203,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c761 : a 151 = false ∨ a 244 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(244,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c772 : a 162 = false ∨ a 163 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(162,false),(163,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c773 : a 162 = false ∨ a 164 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(162,false),(164,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c782 : a 3 = false ∨ a 7 = false ∨ a 162 = true ∨ a 182 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(3,false),(7,false),(162,true),(182,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c786 : a 3 = false ∨ a 11 = false ∨ a 163 = true ∨ a 203 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(3,false),(11,false),(163,true),(203,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c790 : a 3 = false ∨ a 19 = false ∨ a 164 = true ∨ a 244 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(3,false),(19,false),(164,true),(244,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c833 : a 168 = false ∨ a 4 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(168,false),(4,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c837 : a 169 = false ∨ a 4 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(169,false),(4,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c880 : a 173 = false ∨ a 5 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(173,false),(5,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c884 : a 174 = false ∨ a 5 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(174,false),(5,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c921 : a 6 = false ∨ a 7 = false ∨ a 175 = true ∨ a 180 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(6,false),(7,false),(175,true),(180,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c927 : a 178 = false ∨ a 6 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(178,false),(6,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c931 : a 179 = false ∨ a 6 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(179,false),(6,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c940 : a 6 = false ∨ a 7 = false ∨ a 14 = false ∨ a 22 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(6,false),(7,false),(14,false),(22,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c946 : a 175 = false ∨ a 162 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(175,false),(162,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c952 : a 162 = false ∨ a 223 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(162,false),(223,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c953 : a 162 = false ∨ a 264 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(162,false),(264,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c974 : a 7 = false ∨ a 15 = false ∨ a 183 = true ∨ a 223 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(15,false),(183,true),(223,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c978 : a 7 = false ∨ a 23 = false ∨ a 184 = true ∨ a 264 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(23,false),(184,true),(264,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c983 : a 7 = false ∨ a 6 = false ∨ a 3 = false ∨ a 15 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(6,false),(3,false),(15,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c984 : a 7 = false ∨ a 6 = false ∨ a 3 = false ∨ a 23 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(6,false),(3,false),(23,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c989 : a 7 = false ∨ a 3 = false ∨ a 15 = false ∨ a 23 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(7,false),(3,false),(15,false),(23,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1015 : a 186 = false ∨ a 8 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(186,false),(8,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1019 : a 187 = false ∨ a 8 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(187,false),(8,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1025 : a 189 = false ∨ a 8 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(189,false),(8,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1066 : a 192 = false ∨ a 9 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(192,false),(9,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1072 : a 194 = false ∨ a 9 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(194,false),(9,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1094 : a 217 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1104 : a 197 = false ∨ a 199 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(199,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1106 : a 10 = false ∨ a 200 = true ∨ a 186 = true ∨ a 217 = true ∨ a 158 = true ∨ a 279 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(10,false),(200,true),(186,true),(217,true),(158,true),(279,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1113 : a 197 = false ∨ a 10 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(10,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1115 : a 10 = false ∨ a 14 = false ∨ a 197 = true ∨ a 217 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(10,false),(14,false),(197,true),(217,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1116 : a 197 = false ∨ a 217 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(217,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1119 : a 199 = false ∨ a 10 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(10,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1121 : a 10 = false ∨ a 26 = false ∨ a 199 = true ∨ a 279 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(10,false),(26,false),(199,true),(279,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1122 : a 199 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1154 : a 200 = false ∨ a 11 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(200,false),(11,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1164 : a 204 = false ∨ a 11 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(204,false),(11,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1178 : a 210 = false ∨ a 216 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(216,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1188 : a 205 = false ∨ a 206 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(206,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1198 : a 12 = false ∨ a 210 = true ∨ a 216 = true ∨ a 187 = true ∨ a 168 = true ∨ a 289 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(12,false),(210,true),(216,true),(187,true),(168,true),(289,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1199 : a 205 = false ∨ a 12 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(12,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1201 : a 12 = false ∨ a 13 = false ∨ a 205 = true ∨ a 210 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(12,false),(13,false),(205,true),(210,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1202 : a 205 = false ∨ a 210 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(210,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1203 : a 206 = false ∨ a 12 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(12,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1205 : a 12 = false ∨ a 14 = false ∨ a 206 = true ∨ a 216 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(12,false),(14,false),(206,true),(216,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1217 : a 12 = false ∨ a 13 = false ∨ a 14 = false ∨ a 28 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(12,false),(13,false),(14,false),(28,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1228 : a 205 = false ∨ a 294 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(294,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1238 : a 210 = false ∨ a 214 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(214,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1245 : a 13 = false ∨ a 205 = true ∨ a 221 = true ∨ a 192 = true ∨ a 173 = true ∨ a 294 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(13,false),(205,true),(221,true),(192,true),(173,true),(294,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1246 : a 210 = false ∨ a 13 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(13,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1256 : a 214 = false ∨ a 13 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(13,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1258 : a 13 = false ∨ a 29 = false ∨ a 214 = true ∨ a 294 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(13,false),(29,false),(214,true),(294,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1259 : a 214 = false ∨ a 294 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(294,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1262 : a 13 = false ∨ a 12 = false ∨ a 15 = false ∨ a 29 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(13,false),(12,false),(15,false),(29,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1274 : a 206 = false ∨ a 197 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(197,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1284 : a 216 = false ∨ a 217 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(217,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1286 : a 216 = false ∨ a 219 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(219,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1290 : a 14 = false ∨ a 220 = true ∨ a 206 = true ∨ a 197 = true ∨ a 178 = true ∨ a 299 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(220,true),(206,true),(197,true),(178,true),(299,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1295 : a 216 = false ∨ a 14 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(14,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1297 : a 217 = false ∨ a 14 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(14,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1301 : a 219 = false ∨ a 14 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(219,false),(14,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1303 : a 14 = false ∨ a 30 = false ∨ a 219 = true ∨ a 299 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(30,false),(219,true),(299,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1305 : a 14 = false ∨ a 15 = false ∨ a 12 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(15,false),(12,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1311 : a 14 = false ∨ a 12 = false ∨ a 10 = false ∨ a 6 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(12,false),(10,false),(6,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1313 : a 14 = false ∨ a 12 = false ∨ a 6 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(12,false),(6,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1324 : a 183 = false ∨ a 304 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(183,false),(304,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1336 : a 220 = false ∨ a 15 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(220,false),(15,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1338 : a 221 = false ∨ a 15 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(221,false),(15,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1344 : a 224 = false ∨ a 15 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(224,false),(15,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1345 : a 224 = false ∨ a 31 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(224,false),(31,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1346 : a 15 = false ∨ a 31 = false ∨ a 224 = true ∨ a 304 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(15,false),(31,false),(224,true),(304,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1349 : a 15 = false ∨ a 14 = false ∨ a 13 = false ∨ a 7 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(15,false),(14,false),(13,false),(7,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1353 : a 15 = false ∨ a 14 = false ∨ a 7 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(15,false),(14,false),(7,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1356 : a 15 = false ∨ a 13 = false ∨ a 7 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(15,false),(13,false),(7,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1383 : a 226 = false ∨ a 16 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(226,false),(16,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1387 : a 227 = false ∨ a 16 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(227,false),(16,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1391 : a 228 = false ∨ a 16 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(228,false),(16,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1434 : a 232 = false ∨ a 17 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(232,false),(17,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1438 : a 233 = false ∨ a 17 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(233,false),(17,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1461 : a 257 = false ∨ a 278 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(278,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1471 : a 237 = false ∨ a 238 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(238,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1474 : a 18 = false ∨ a 240 = true ∨ a 226 = true ∨ a 257 = true ∨ a 278 = true ∨ a 159 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(18,false),(240,true),(226,true),(257,true),(278,true),(159,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1481 : a 237 = false ∨ a 18 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(18,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1483 : a 18 = false ∨ a 22 = false ∨ a 237 = true ∨ a 257 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(18,false),(22,false),(237,true),(257,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1484 : a 237 = false ∨ a 257 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(257,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1485 : a 238 = false ∨ a 18 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(18,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1487 : a 18 = false ∨ a 26 = false ∨ a 238 = true ∨ a 278 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(18,false),(26,false),(238,true),(278,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1488 : a 238 = false ∨ a 278 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(278,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1522 : a 240 = false ∨ a 19 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(240,false),(19,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1530 : a 243 = false ∨ a 19 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(243,false),(19,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1546 : a 250 = false ∨ a 256 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(256,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1556 : a 245 = false ∨ a 246 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(246,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1566 : a 20 = false ∨ a 250 = true ∨ a 256 = true ∨ a 227 = true ∨ a 288 = true ∨ a 169 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(20,false),(250,true),(256,true),(227,true),(288,true),(169,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1567 : a 245 = false ∨ a 20 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(20,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1568 : a 245 = false ∨ a 21 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(21,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1569 : a 20 = false ∨ a 21 = false ∨ a 245 = true ∨ a 250 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(20,false),(21,false),(245,true),(250,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1570 : a 245 = false ∨ a 250 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(250,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1571 : a 246 = false ∨ a 20 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(20,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1573 : a 20 = false ∨ a 22 = false ∨ a 246 = true ∨ a 256 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(20,false),(22,false),(246,true),(256,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1574 : a 246 = false ∨ a 256 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(256,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1584 : a 20 = false ∨ a 21 = false ∨ a 22 = false ∨ a 28 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(20,false),(21,false),(22,false),(28,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1595 : a 245 = false ∨ a 293 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(293,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1605 : a 250 = false ∨ a 253 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(253,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1613 : a 21 = false ∨ a 245 = true ∨ a 261 = true ∨ a 232 = true ∨ a 293 = true ∨ a 174 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(21,false),(245,true),(261,true),(232,true),(293,true),(174,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1614 : a 250 = false ∨ a 21 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(21,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1622 : a 253 = false ∨ a 21 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(21,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1624 : a 21 = false ∨ a 29 = false ∨ a 253 = true ∨ a 293 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(21,false),(29,false),(253,true),(293,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1642 : a 246 = false ∨ a 237 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(237,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1644 : a 246 = false ∨ a 179 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(179,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1646 : a 237 = false ∨ a 179 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(179,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1652 : a 256 = false ∨ a 257 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(257,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1653 : a 256 = false ∨ a 258 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(258,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1658 : a 22 = false ∨ a 260 = true ∨ a 246 = true ∨ a 237 = true ∨ a 298 = true ∨ a 179 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(260,true),(246,true),(237,true),(298,true),(179,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1663 : a 256 = false ∨ a 22 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(22,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1665 : a 257 = false ∨ a 22 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(22,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1666 : a 257 = false ∨ a 18 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(18,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1667 : a 258 = false ∨ a 22 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(258,false),(22,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1669 : a 22 = false ∨ a 30 = false ∨ a 258 = true ∨ a 298 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(30,false),(258,true),(298,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1670 : a 258 = false ∨ a 298 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(258,false),(298,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1673 : a 22 = false ∨ a 23 = false ∨ a 20 = false ∨ a 18 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(23,false),(20,false),(18,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1679 : a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(20,false),(18,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1680 : a 22 = false ∨ a 20 = false ∨ a 18 = false ∨ a 6 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(20,false),(18,false),(6,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1681 : a 22 = false ∨ a 20 = false ∨ a 30 = false ∨ a 6 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(20,false),(30,false),(6,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1682 : a 22 = false ∨ a 18 = false ∨ a 30 = false ∨ a 6 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(22,false),(18,false),(30,false),(6,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1704 : a 260 = false ∨ a 23 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(260,false),(23,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1706 : a 261 = false ∨ a 23 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(261,false),(23,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1710 : a 263 = false ∨ a 23 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(263,false),(23,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1718 : a 23 = false ∨ a 22 = false ∨ a 21 = false ∨ a 7 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(23,false),(22,false),(21,false),(7,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1721 : a 23 = false ∨ a 22 = false ∨ a 31 = false ∨ a 7 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(23,false),(22,false),(31,false),(7,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1724 : a 23 = false ∨ a 21 = false ∨ a 31 = false ∨ a 7 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(23,false),(21,false),(31,false),(7,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1736 : a 265 = false ∨ a 266 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(266,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1746 : a 24 = false ∨ a 270 = true ∨ a 276 = true ∨ a 287 = true ∨ a 228 = true ∨ a 189 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(270,true),(276,true),(287,true),(228,true),(189,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1747 : a 265 = false ∨ a 24 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(24,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1749 : a 24 = false ∨ a 25 = false ∨ a 265 = true ∨ a 270 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(25,false),(265,true),(270,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1751 : a 266 = false ∨ a 24 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(24,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1752 : a 266 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1753 : a 24 = false ∨ a 26 = false ∨ a 266 = true ∨ a 276 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(26,false),(266,true),(276,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1763 : a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 28 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(25,false),(26,false),(28,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1777 : a 281 = false ∨ a 292 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(292,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1783 : a 270 = false ∨ a 271 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(271,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1784 : a 270 = false ∨ a 272 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(272,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1787 : a 271 = false ∨ a 272 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(272,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1793 : a 25 = false ∨ a 265 = true ∨ a 281 = true ∨ a 292 = true ∨ a 233 = true ∨ a 194 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(265,true),(281,true),(292,true),(233,true),(194,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1794 : a 270 = false ∨ a 25 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(25,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1795 : a 270 = false ∨ a 24 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(24,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1796 : a 271 = false ∨ a 25 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(25,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1798 : a 25 = false ∨ a 27 = false ∨ a 271 = true ∨ a 281 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(27,false),(271,true),(281,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1802 : a 25 = false ∨ a 29 = false ∨ a 272 = true ∨ a 292 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(29,false),(272,true),(292,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1808 : a 25 = false ∨ a 24 = false ∨ a 27 = false ∨ a 29 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(24,false),(27,false),(29,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1820 : a 280 = false ∨ a 238 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(238,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1821 : a 280 = false ∨ a 199 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(199,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1823 : a 266 = false ∨ a 238 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(238,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1824 : a 266 = false ∨ a 199 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(199,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1828 : a 275 = false ∨ a 276 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(276,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1830 : a 275 = false ∨ a 278 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(278,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1831 : a 275 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1833 : a 276 = false ∨ a 278 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(278,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1834 : a 276 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1835 : a 277 = false ∨ a 278 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(277,false),(278,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1836 : a 277 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(277,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1837 : a 278 = false ∨ a 279 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(279,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1838 : a 26 = false ∨ a 280 = true ∨ a 266 = true ∨ a 297 = true ∨ a 238 = true ∨ a 199 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(280,true),(266,true),(297,true),(238,true),(199,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1839 : a 275 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1841 : a 26 = false ∨ a 27 = false ∨ a 275 = true ∨ a 280 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(275,true),(280,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1843 : a 276 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1845 : a 277 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(277,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1849 : a 278 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1851 : a 279 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1853 : a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(24,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1854 : a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 18 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(24,false),(18,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1855 : a 26 = false ∨ a 27 = false ∨ a 24 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(24,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1856 : a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 18 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(30,false),(18,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1857 : a 26 = false ∨ a 27 = false ∨ a 30 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(30,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1858 : a 26 = false ∨ a 27 = false ∨ a 18 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(27,false),(18,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1859 : a 26 = false ∨ a 24 = false ∨ a 30 = false ∨ a 18 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(24,false),(30,false),(18,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1861 : a 26 = false ∨ a 24 = false ∨ a 18 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(24,false),(18,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1862 : a 26 = false ∨ a 30 = false ∨ a 18 = false ∨ a 10 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(26,false),(30,false),(18,false),(10,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1873 : a 280 = false ∨ a 281 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(281,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1874 : a 280 = false ∨ a 282 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(282,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1877 : a 281 = false ∨ a 282 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(282,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1883 : a 27 = false ∨ a 275 = true ∨ a 271 = true ∨ a 302 = true ∨ a 243 = true ∨ a 204 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(27,false),(275,true),(271,true),(302,true),(243,true),(204,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1884 : a 280 = false ∨ a 27 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(27,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1885 : a 280 = false ∨ a 26 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(26,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1886 : a 281 = false ∨ a 27 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(27,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1888 : a 282 = false ∨ a 27 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(282,false),(27,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1891 : a 282 = false ∨ a 302 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(282,false),(302,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1896 : a 27 = false ∨ a 26 = false ∨ a 25 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(27,false),(26,false),(25,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1922 : a 286 = false ∨ a 289 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(286,false),(289,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1923 : a 287 = false ∨ a 288 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(287,false),(288,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1924 : a 287 = false ∨ a 289 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(287,false),(289,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1925 : a 288 = false ∨ a 289 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(288,false),(289,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1927 : a 285 = false ∨ a 28 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(285,false),(28,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1931 : a 286 = false ∨ a 28 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(286,false),(28,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1935 : a 287 = false ∨ a 28 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(287,false),(28,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1937 : a 288 = false ∨ a 28 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(288,false),(28,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1938 : a 288 = false ∨ a 20 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(288,false),(20,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1939 : a 289 = false ∨ a 28 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(289,false),(28,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1940 : a 289 = false ∨ a 12 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(289,false),(12,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1944 : a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 20 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(29,false),(24,false),(20,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1945 : a 28 = false ∨ a 29 = false ∨ a 24 = false ∨ a 12 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(29,false),(24,false),(12,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1946 : a 28 = false ∨ a 29 = false ∨ a 20 = false ∨ a 12 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(29,false),(20,false),(12,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1948 : a 28 = false ∨ a 30 = false ∨ a 24 = false ∨ a 12 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(30,false),(24,false),(12,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1949 : a 28 = false ∨ a 30 = false ∨ a 20 = false ∨ a 12 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(30,false),(20,false),(12,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1950 : a 28 = false ∨ a 24 = false ∨ a 20 = false ∨ a 12 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(24,false),(20,false),(12,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1958 : a 272 = false ∨ a 253 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(253,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1959 : a 272 = false ∨ a 214 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(214,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1965 : a 291 = false ∨ a 292 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(291,false),(292,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1966 : a 291 = false ∨ a 293 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(291,false),(293,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1967 : a 291 = false ∨ a 294 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(291,false),(294,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1968 : a 292 = false ∨ a 293 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(293,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1969 : a 292 = false ∨ a 294 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(294,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1970 : a 293 = false ∨ a 294 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(294,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1971 : a 29 = false ∨ a 285 = true ∨ a 301 = true ∨ a 272 = true ∨ a 253 = true ∨ a 214 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(285,true),(301,true),(272,true),(253,true),(214,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1974 : a 291 = false ∨ a 29 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(291,false),(29,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1978 : a 292 = false ∨ a 29 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(29,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1979 : a 292 = false ∨ a 25 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(25,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1980 : a 293 = false ∨ a 29 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(29,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1981 : a 293 = false ∨ a 21 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(21,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1982 : a 294 = false ∨ a 29 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(29,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1984 : a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 25 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(31,false),(25,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1985 : a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 21 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(31,false),(21,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1986 : a 29 = false ∨ a 28 = false ∨ a 31 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(31,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1987 : a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 21 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(25,false),(21,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1988 : a 29 = false ∨ a 28 = false ∨ a 25 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(25,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1989 : a 29 = false ∨ a 28 = false ∨ a 21 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(28,false),(21,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1990 : a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 21 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(31,false),(25,false),(21,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1991 : a 29 = false ∨ a 31 = false ∨ a 25 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(31,false),(25,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1992 : a 29 = false ∨ a 31 = false ∨ a 21 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(31,false),(21,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c1993 : a 29 = false ∨ a 25 = false ∨ a 21 = false ∨ a 13 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(29,false),(25,false),(21,false),(13,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2006 : a 295 = false ∨ a 298 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(295,false),(298,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2013 : a 298 = false ∨ a 299 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(298,false),(299,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2014 : a 30 = false ∨ a 300 = true ∨ a 286 = true ∨ a 277 = true ∨ a 258 = true ∨ a 219 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(300,true),(286,true),(277,true),(258,true),(219,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2015 : a 295 = false ∨ a 30 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(295,false),(30,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2021 : a 297 = false ∨ a 30 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(297,false),(30,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2023 : a 298 = false ∨ a 30 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(298,false),(30,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2025 : a 299 = false ∨ a 30 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(299,false),(30,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2027 : a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 26 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(28,false),(26,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2028 : a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 22 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(28,false),(22,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2029 : a 30 = false ∨ a 31 = false ∨ a 28 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(28,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2030 : a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 22 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(26,false),(22,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2031 : a 30 = false ∨ a 31 = false ∨ a 26 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(26,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2032 : a 30 = false ∨ a 31 = false ∨ a 22 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(31,false),(22,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2033 : a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 22 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(28,false),(26,false),(22,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2034 : a 30 = false ∨ a 28 = false ∨ a 26 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(28,false),(26,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2035 : a 30 = false ∨ a 28 = false ∨ a 22 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(28,false),(22,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2036 : a 30 = false ∨ a 26 = false ∨ a 22 = false ∨ a 14 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(30,false),(26,false),(22,false),(14,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2057 : a 31 = false ∨ a 295 = true ∨ a 291 = true ∨ a 282 = true ∨ a 263 = true ∨ a 224 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(31,false),(295,true),(291,true),(282,true),(263,true),(224,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2058 : a 300 = false ∨ a 31 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(300,false),(31,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2060 : a 301 = false ∨ a 31 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(301,false),(31,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2062 : a 302 = false ∨ a 31 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(302,false),(31,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2068 : a 31 = false ∨ a 30 = false ∨ a 29 = false ∨ a 27 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(31,false),(30,false),(29,false),(27,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2070 : a 31 = false ∨ a 30 = false ∨ a 29 = false ∨ a 15 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(31,false),(30,false),(29,false),(15,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2075 : a 31 = false ∨ a 29 = false ∨ a 27 = false ∨ a 15 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(31,false),(29,false),(27,false),(15,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2081 : a 305 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(305,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2085 : a 145 = false ∨ a 305 = true ∨ a 308 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(145,false),(305,true),(308,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2127 : a 151 = false ∨ a 308 = true ∨ a 314 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(151,false),(308,true),(314,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2232 : a 162 = false ∨ a 314 = false ∨ a 326 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(162,false),(314,false),(326,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2358 : a 179 = false ∨ a 323 = true ∨ a 371 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(179,false),(323,true),(371,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2367 : a 180 = false ∨ a 326 = false ∨ a 323 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(180,false),(326,false),(323,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2407 : a 184 = false ∨ a 326 = false ∨ a 374 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(184,false),(326,false),(374,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2511 : a 197 = false ∨ a 335 = false ∨ a 347 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(335,false),(347,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2512 : a 197 = false ∨ a 335 = true ∨ a 347 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(335,true),(347,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2513 : a 197 = false ∨ a 336 = false ∨ a 348 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(336,false),(348,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2514 : a 197 = false ∨ a 336 = true ∨ a 348 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(336,true),(348,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2515 : a 197 = false ∨ a 337 = false ∨ a 349 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(337,false),(349,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2516 : a 197 = false ∨ a 337 = true ∨ a 349 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(197,false),(337,true),(349,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2523 : a 199 = false ∨ a 335 = false ∨ a 383 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(335,false),(383,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2524 : a 199 = false ∨ a 335 = true ∨ a 383 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(335,true),(383,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2525 : a 199 = false ∨ a 336 = false ∨ a 384 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(336,false),(384,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2526 : a 199 = false ∨ a 336 = true ∨ a 384 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(336,true),(384,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2527 : a 199 = false ∨ a 337 = false ∨ a 385 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(337,false),(385,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2528 : a 199 = false ∨ a 337 = true ∨ a 385 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(199,false),(337,true),(385,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2582 : a 205 = false ∨ a 341 = false ∨ a 344 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(341,false),(344,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2583 : a 205 = false ∨ a 341 = true ∨ a 344 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(341,true),(344,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2584 : a 205 = false ∨ a 342 = false ∨ a 345 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(342,false),(345,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2585 : a 205 = false ∨ a 342 = true ∨ a 345 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(342,true),(345,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2586 : a 205 = false ∨ a 343 = false ∨ a 346 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(343,false),(346,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2587 : a 205 = false ∨ a 343 = true ∨ a 346 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(205,false),(343,true),(346,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2588 : a 206 = false ∨ a 341 = false ∨ a 347 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(341,false),(347,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2589 : a 206 = false ∨ a 341 = true ∨ a 347 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(341,true),(347,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2590 : a 206 = false ∨ a 342 = false ∨ a 348 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(342,false),(348,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2591 : a 206 = false ∨ a 342 = true ∨ a 348 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(342,true),(348,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2592 : a 206 = false ∨ a 343 = false ∨ a 349 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(343,false),(349,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2593 : a 206 = false ∨ a 343 = true ∨ a 349 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(206,false),(343,true),(349,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2612 : a 407 = false ∨ a 344 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(407,false),(344,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2613 : a 407 = false ∨ a 345 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(407,false),(345,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2614 : a 344 = false ∨ a 345 = false ∨ a 407 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(344,false),(345,false),(407,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2615 : a 210 = false ∨ a 344 = true ∨ a 341 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(344,true),(341,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2616 : a 210 = false ∨ a 344 = false ∨ a 341 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(344,false),(341,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2617 : a 210 = false ∨ a 345 = false ∨ a 344 = false ∨ a 342 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(345,false),(344,false),(342,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2618 : a 210 = false ∨ a 345 = true ∨ a 344 = true ∨ a 342 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(345,true),(344,true),(342,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2619 : a 210 = false ∨ a 345 = true ∨ a 344 = false ∨ a 342 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(345,true),(344,false),(342,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2621 : a 210 = false ∨ a 346 = false ∨ a 407 = false ∨ a 343 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(346,false),(407,false),(343,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2622 : a 210 = false ∨ a 346 = true ∨ a 407 = true ∨ a 343 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(346,true),(407,true),(343,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2623 : a 210 = false ∨ a 346 = true ∨ a 407 = false ∨ a 343 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(346,true),(407,false),(343,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2624 : a 210 = false ∨ a 346 = false ∨ a 407 = true ∨ a 343 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(210,false),(346,false),(407,true),(343,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2655 : a 214 = false ∨ a 344 = true ∨ a 392 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(344,true),(392,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2656 : a 214 = false ∨ a 344 = false ∨ a 392 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(344,false),(392,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2659 : a 214 = false ∨ a 345 = true ∨ a 344 = false ∨ a 393 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(345,true),(344,false),(393,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2660 : a 214 = false ∨ a 345 = false ∨ a 344 = true ∨ a 393 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(345,false),(344,true),(393,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2661 : a 214 = false ∨ a 346 = false ∨ a 407 = false ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(346,false),(407,false),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2662 : a 214 = false ∨ a 346 = true ∨ a 407 = true ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(346,true),(407,true),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2663 : a 214 = false ∨ a 346 = true ∨ a 407 = false ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(346,true),(407,false),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2664 : a 214 = false ∨ a 346 = false ∨ a 407 = true ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(214,false),(346,false),(407,true),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2665 : a 408 = false ∨ a 347 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(408,false),(347,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2666 : a 408 = false ∨ a 348 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(408,false),(348,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2667 : a 347 = false ∨ a 348 = false ∨ a 408 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(347,false),(348,false),(408,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2678 : a 216 = false ∨ a 347 = true ∨ a 341 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(347,true),(341,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2679 : a 216 = false ∨ a 347 = false ∨ a 341 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(347,false),(341,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2681 : a 216 = false ∨ a 348 = true ∨ a 347 = true ∨ a 342 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(348,true),(347,true),(342,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2682 : a 216 = false ∨ a 348 = true ∨ a 347 = false ∨ a 342 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(348,true),(347,false),(342,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2683 : a 216 = false ∨ a 348 = false ∨ a 347 = true ∨ a 342 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(348,false),(347,true),(342,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2684 : a 216 = false ∨ a 349 = false ∨ a 408 = false ∨ a 343 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(349,false),(408,false),(343,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2685 : a 216 = false ∨ a 349 = true ∨ a 408 = true ∨ a 343 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(349,true),(408,true),(343,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2686 : a 216 = false ∨ a 349 = true ∨ a 408 = false ∨ a 343 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(349,true),(408,false),(343,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2687 : a 216 = false ∨ a 349 = false ∨ a 408 = true ∨ a 343 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(216,false),(349,false),(408,true),(343,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2688 : a 217 = false ∨ a 347 = true ∨ a 335 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(347,true),(335,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2689 : a 217 = false ∨ a 347 = false ∨ a 335 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(347,false),(335,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2691 : a 217 = false ∨ a 348 = true ∨ a 347 = true ∨ a 336 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(348,true),(347,true),(336,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2692 : a 217 = false ∨ a 348 = true ∨ a 347 = false ∨ a 336 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(348,true),(347,false),(336,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2693 : a 217 = false ∨ a 348 = false ∨ a 347 = true ∨ a 336 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(348,false),(347,true),(336,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2694 : a 217 = false ∨ a 349 = false ∨ a 408 = false ∨ a 337 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(349,false),(408,false),(337,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2695 : a 217 = false ∨ a 349 = true ∨ a 408 = true ∨ a 337 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(349,true),(408,true),(337,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2696 : a 217 = false ∨ a 349 = true ∨ a 408 = false ∨ a 337 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(349,true),(408,false),(337,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2697 : a 217 = false ∨ a 349 = false ∨ a 408 = true ∨ a 337 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(217,false),(349,false),(408,true),(337,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2843 : a 237 = false ∨ a 359 = false ∨ a 371 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(359,false),(371,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2844 : a 237 = false ∨ a 359 = true ∨ a 371 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(359,true),(371,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2845 : a 237 = false ∨ a 360 = false ∨ a 372 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(360,false),(372,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2846 : a 237 = false ∨ a 360 = true ∨ a 372 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(360,true),(372,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2847 : a 237 = false ∨ a 361 = false ∨ a 373 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(361,false),(373,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2848 : a 237 = false ∨ a 361 = true ∨ a 373 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(237,false),(361,true),(373,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2849 : a 238 = false ∨ a 359 = false ∨ a 383 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(359,false),(383,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2850 : a 238 = false ∨ a 359 = true ∨ a 383 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(359,true),(383,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2851 : a 238 = false ∨ a 360 = false ∨ a 384 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(360,false),(384,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2852 : a 238 = false ∨ a 360 = true ∨ a 384 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(360,true),(384,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2853 : a 238 = false ∨ a 361 = false ∨ a 385 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(361,false),(385,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2854 : a 238 = false ∨ a 361 = true ∨ a 385 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(238,false),(361,true),(385,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2914 : a 245 = false ∨ a 365 = false ∨ a 368 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(365,false),(368,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2915 : a 245 = false ∨ a 365 = true ∨ a 368 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(365,true),(368,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2916 : a 245 = false ∨ a 366 = false ∨ a 369 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(366,false),(369,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2917 : a 245 = false ∨ a 366 = true ∨ a 369 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(366,true),(369,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2918 : a 245 = false ∨ a 367 = false ∨ a 370 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(367,false),(370,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2919 : a 245 = false ∨ a 367 = true ∨ a 370 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(245,false),(367,true),(370,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2920 : a 246 = false ∨ a 365 = false ∨ a 371 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(365,false),(371,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2921 : a 246 = false ∨ a 365 = true ∨ a 371 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(365,true),(371,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2922 : a 246 = false ∨ a 366 = false ∨ a 372 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(366,false),(372,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2923 : a 246 = false ∨ a 366 = true ∨ a 372 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(366,true),(372,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2924 : a 246 = false ∨ a 367 = false ∨ a 373 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(367,false),(373,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2925 : a 246 = false ∨ a 367 = true ∨ a 373 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(246,false),(367,true),(373,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2944 : a 411 = false ∨ a 368 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(411,false),(368,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2945 : a 411 = false ∨ a 369 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(411,false),(369,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2946 : a 368 = false ∨ a 369 = false ∨ a 411 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(368,false),(369,false),(411,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2947 : a 250 = false ∨ a 368 = true ∨ a 365 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(368,true),(365,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2948 : a 250 = false ∨ a 368 = false ∨ a 365 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(368,false),(365,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2949 : a 250 = false ∨ a 369 = false ∨ a 368 = false ∨ a 366 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(369,false),(368,false),(366,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2950 : a 250 = false ∨ a 369 = true ∨ a 368 = true ∨ a 366 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(369,true),(368,true),(366,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2951 : a 250 = false ∨ a 369 = true ∨ a 368 = false ∨ a 366 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(369,true),(368,false),(366,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2952 : a 250 = false ∨ a 369 = false ∨ a 368 = true ∨ a 366 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(369,false),(368,true),(366,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2953 : a 250 = false ∨ a 370 = false ∨ a 411 = false ∨ a 367 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(370,false),(411,false),(367,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2954 : a 250 = false ∨ a 370 = true ∨ a 411 = true ∨ a 367 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(370,true),(411,true),(367,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2955 : a 250 = false ∨ a 370 = true ∨ a 411 = false ∨ a 367 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(370,true),(411,false),(367,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2956 : a 250 = false ∨ a 370 = false ∨ a 411 = true ∨ a 367 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(250,false),(370,false),(411,true),(367,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2977 : a 253 = false ∨ a 368 = true ∨ a 392 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(368,true),(392,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2978 : a 253 = false ∨ a 368 = false ∨ a 392 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(368,false),(392,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2980 : a 253 = false ∨ a 369 = true ∨ a 368 = true ∨ a 393 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(369,true),(368,true),(393,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2982 : a 253 = false ∨ a 369 = false ∨ a 368 = true ∨ a 393 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(369,false),(368,true),(393,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2983 : a 253 = false ∨ a 370 = false ∨ a 411 = false ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(370,false),(411,false),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2984 : a 253 = false ∨ a 370 = true ∨ a 411 = true ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(370,true),(411,true),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2985 : a 253 = false ∨ a 370 = true ∨ a 411 = false ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(370,true),(411,false),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2986 : a 253 = false ∨ a 370 = false ∨ a 411 = true ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(253,false),(370,false),(411,true),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2997 : a 412 = false ∨ a 371 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(412,false),(371,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2998 : a 412 = false ∨ a 372 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(412,false),(372,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c2999 : a 371 = false ∨ a 372 = false ∨ a 412 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(371,false),(372,false),(412,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3010 : a 256 = false ∨ a 371 = true ∨ a 365 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(371,true),(365,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3011 : a 256 = false ∨ a 371 = false ∨ a 365 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(371,false),(365,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3012 : a 256 = false ∨ a 372 = false ∨ a 371 = false ∨ a 366 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(372,false),(371,false),(366,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3013 : a 256 = false ∨ a 372 = true ∨ a 371 = true ∨ a 366 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(372,true),(371,true),(366,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3014 : a 256 = false ∨ a 372 = true ∨ a 371 = false ∨ a 366 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(372,true),(371,false),(366,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3015 : a 256 = false ∨ a 372 = false ∨ a 371 = true ∨ a 366 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(372,false),(371,true),(366,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3016 : a 256 = false ∨ a 373 = false ∨ a 412 = false ∨ a 367 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(373,false),(412,false),(367,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3017 : a 256 = false ∨ a 373 = true ∨ a 412 = true ∨ a 367 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(373,true),(412,true),(367,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3018 : a 256 = false ∨ a 373 = true ∨ a 412 = false ∨ a 367 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(373,true),(412,false),(367,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3019 : a 256 = false ∨ a 373 = false ∨ a 412 = true ∨ a 367 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(256,false),(373,false),(412,true),(367,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3020 : a 257 = false ∨ a 371 = true ∨ a 359 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(371,true),(359,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3021 : a 257 = false ∨ a 371 = false ∨ a 359 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(371,false),(359,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3023 : a 257 = false ∨ a 372 = true ∨ a 371 = true ∨ a 360 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(372,true),(371,true),(360,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3025 : a 257 = false ∨ a 372 = false ∨ a 371 = true ∨ a 360 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(372,false),(371,true),(360,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3026 : a 257 = false ∨ a 373 = false ∨ a 412 = false ∨ a 361 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(373,false),(412,false),(361,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3027 : a 257 = false ∨ a 373 = true ∨ a 412 = true ∨ a 361 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(373,true),(412,true),(361,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3028 : a 257 = false ∨ a 373 = true ∨ a 412 = false ∨ a 361 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 27 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(373,true),(412,false),(361,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3029 : a 257 = false ∨ a 373 = false ∨ a 412 = true ∨ a 361 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.1.2) 28 (by decide +kernel)
      change CNF.Clause.eval a [(257,false),(373,false),(412,true),(361,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3051 : a 260 = false ∨ a 374 = true ∨ a 371 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(260,false),(374,true),(371,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3080 : a 265 = false ∨ a 377 = false ∨ a 380 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(377,false),(380,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3081 : a 265 = false ∨ a 377 = true ∨ a 380 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(377,true),(380,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3082 : a 265 = false ∨ a 378 = false ∨ a 381 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(378,false),(381,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3084 : a 265 = false ∨ a 379 = false ∨ a 382 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(379,false),(382,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3085 : a 265 = false ∨ a 379 = true ∨ a 382 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(265,false),(379,true),(382,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3086 : a 266 = false ∨ a 377 = false ∨ a 383 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(377,false),(383,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3087 : a 266 = false ∨ a 377 = true ∨ a 383 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(377,true),(383,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3088 : a 266 = false ∨ a 378 = false ∨ a 384 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(378,false),(384,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3089 : a 266 = false ∨ a 378 = true ∨ a 384 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(378,true),(384,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3090 : a 266 = false ∨ a 379 = false ∨ a 385 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(379,false),(385,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3091 : a 266 = false ∨ a 379 = true ∨ a 385 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(266,false),(379,true),(385,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3110 : a 413 = false ∨ a 380 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 29 (by decide +kernel)
      change CNF.Clause.eval a [(413,false),(380,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3111 : a 413 = false ∨ a 381 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(413,false),(381,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3112 : a 380 = false ∨ a 381 = false ∨ a 413 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(380,false),(381,false),(413,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3113 : a 270 = false ∨ a 380 = true ∨ a 377 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(380,true),(377,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3114 : a 270 = false ∨ a 380 = false ∨ a 377 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(380,false),(377,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3115 : a 270 = false ∨ a 381 = false ∨ a 380 = false ∨ a 378 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(381,false),(380,false),(378,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3118 : a 270 = false ∨ a 381 = false ∨ a 380 = true ∨ a 378 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(381,false),(380,true),(378,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3119 : a 270 = false ∨ a 382 = false ∨ a 413 = false ∨ a 379 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(382,false),(413,false),(379,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3120 : a 270 = false ∨ a 382 = true ∨ a 413 = true ∨ a 379 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(382,true),(413,true),(379,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3121 : a 270 = false ∨ a 382 = true ∨ a 413 = false ∨ a 379 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(382,true),(413,false),(379,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3122 : a 270 = false ∨ a 382 = false ∨ a 413 = true ∨ a 379 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(270,false),(382,false),(413,true),(379,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3123 : a 271 = false ∨ a 380 = true ∨ a 386 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(380,true),(386,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3124 : a 271 = false ∨ a 380 = false ∨ a 386 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(380,false),(386,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3125 : a 271 = false ∨ a 381 = false ∨ a 380 = false ∨ a 387 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(381,false),(380,false),(387,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3127 : a 271 = false ∨ a 381 = true ∨ a 380 = false ∨ a 387 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(381,true),(380,false),(387,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3129 : a 271 = false ∨ a 382 = false ∨ a 413 = false ∨ a 388 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(382,false),(413,false),(388,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3130 : a 271 = false ∨ a 382 = true ∨ a 413 = true ∨ a 388 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(382,true),(413,true),(388,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3131 : a 271 = false ∨ a 382 = true ∨ a 413 = false ∨ a 388 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(382,true),(413,false),(388,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3132 : a 271 = false ∨ a 382 = false ∨ a 413 = true ∨ a 388 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(271,false),(382,false),(413,true),(388,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3133 : a 272 = false ∨ a 380 = true ∨ a 392 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(380,true),(392,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3134 : a 272 = false ∨ a 380 = false ∨ a 392 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(380,false),(392,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3135 : a 272 = false ∨ a 381 = false ∨ a 380 = false ∨ a 393 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(381,false),(380,false),(393,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3137 : a 272 = false ∨ a 381 = true ∨ a 380 = false ∨ a 393 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(381,true),(380,false),(393,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3138 : a 272 = false ∨ a 381 = false ∨ a 380 = true ∨ a 393 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(381,false),(380,true),(393,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3139 : a 272 = false ∨ a 382 = false ∨ a 413 = false ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(382,false),(413,false),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3140 : a 272 = false ∨ a 382 = true ∨ a 413 = true ∨ a 394 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(382,true),(413,true),(394,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3141 : a 272 = false ∨ a 382 = true ∨ a 413 = false ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(382,true),(413,false),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3142 : a 272 = false ∨ a 382 = false ∨ a 413 = true ∨ a 394 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(272,false),(382,false),(413,true),(394,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3163 : a 414 = false ∨ a 383 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(414,false),(383,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3164 : a 414 = false ∨ a 384 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(414,false),(384,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3165 : a 383 = false ∨ a 384 = false ∨ a 414 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(383,false),(384,false),(414,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3166 : a 275 = false ∨ a 383 = true ∨ a 386 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(383,true),(386,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3167 : a 275 = false ∨ a 383 = false ∨ a 386 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(383,false),(386,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3171 : a 275 = false ∨ a 384 = false ∨ a 383 = true ∨ a 387 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(384,false),(383,true),(387,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3172 : a 275 = false ∨ a 385 = false ∨ a 414 = false ∨ a 388 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(385,false),(414,false),(388,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3173 : a 275 = false ∨ a 385 = true ∨ a 414 = true ∨ a 388 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(385,true),(414,true),(388,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3174 : a 275 = false ∨ a 385 = true ∨ a 414 = false ∨ a 388 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(385,true),(414,false),(388,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3175 : a 275 = false ∨ a 385 = false ∨ a 414 = true ∨ a 388 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(275,false),(385,false),(414,true),(388,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3176 : a 276 = false ∨ a 383 = true ∨ a 377 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(383,true),(377,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3177 : a 276 = false ∨ a 383 = false ∨ a 377 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(383,false),(377,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3180 : a 276 = false ∨ a 384 = true ∨ a 383 = false ∨ a 378 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(384,true),(383,false),(378,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3181 : a 276 = false ∨ a 384 = false ∨ a 383 = true ∨ a 378 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(384,false),(383,true),(378,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3182 : a 276 = false ∨ a 385 = false ∨ a 414 = false ∨ a 379 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(385,false),(414,false),(379,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3183 : a 276 = false ∨ a 385 = true ∨ a 414 = true ∨ a 379 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(385,true),(414,true),(379,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3184 : a 276 = false ∨ a 385 = true ∨ a 414 = false ∨ a 379 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(385,true),(414,false),(379,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3185 : a 276 = false ∨ a 385 = false ∨ a 414 = true ∨ a 379 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 24 (by decide +kernel)
      change CNF.Clause.eval a [(276,false),(385,false),(414,true),(379,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3196 : a 278 = false ∨ a 383 = true ∨ a 359 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(383,true),(359,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3197 : a 278 = false ∨ a 383 = false ∨ a 359 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(383,false),(359,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3198 : a 278 = false ∨ a 384 = false ∨ a 383 = false ∨ a 360 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(384,false),(383,false),(360,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3199 : a 278 = false ∨ a 384 = true ∨ a 383 = true ∨ a 360 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(384,true),(383,true),(360,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3200 : a 278 = false ∨ a 384 = true ∨ a 383 = false ∨ a 360 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(384,true),(383,false),(360,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3202 : a 278 = false ∨ a 385 = false ∨ a 414 = false ∨ a 361 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(385,false),(414,false),(361,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3203 : a 278 = false ∨ a 385 = true ∨ a 414 = true ∨ a 361 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(385,true),(414,true),(361,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3204 : a 278 = false ∨ a 385 = true ∨ a 414 = false ∨ a 361 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(385,true),(414,false),(361,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3205 : a 278 = false ∨ a 385 = false ∨ a 414 = true ∨ a 361 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(278,false),(385,false),(414,true),(361,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3206 : a 279 = false ∨ a 383 = true ∨ a 335 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(383,true),(335,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3207 : a 279 = false ∨ a 383 = false ∨ a 335 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(383,false),(335,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3208 : a 279 = false ∨ a 384 = false ∨ a 383 = false ∨ a 336 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(384,false),(383,false),(336,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3209 : a 279 = false ∨ a 384 = true ∨ a 383 = true ∨ a 336 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 8 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(384,true),(383,true),(336,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3210 : a 279 = false ∨ a 384 = true ∨ a 383 = false ∨ a 336 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(384,true),(383,false),(336,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3211 : a 279 = false ∨ a 384 = false ∨ a 383 = true ∨ a 336 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(384,false),(383,true),(336,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3212 : a 279 = false ∨ a 385 = false ∨ a 414 = false ∨ a 337 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 11 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(385,false),(414,false),(337,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3213 : a 279 = false ∨ a 385 = true ∨ a 414 = true ∨ a 337 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 12 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(385,true),(414,true),(337,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3214 : a 279 = false ∨ a 385 = true ∨ a 414 = false ∨ a 337 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 13 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(385,true),(414,false),(337,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3215 : a 279 = false ∨ a 385 = false ∨ a 414 = true ∨ a 337 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 14 (by decide +kernel)
      change CNF.Clause.eval a [(279,false),(385,false),(414,true),(337,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3216 : a 280 = false ∨ a 386 = false ∨ a 383 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 15 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(386,false),(383,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3217 : a 280 = false ∨ a 386 = true ∨ a 383 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 16 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(386,true),(383,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3218 : a 280 = false ∨ a 387 = false ∨ a 384 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(387,false),(384,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3219 : a 280 = false ∨ a 387 = true ∨ a 384 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(387,true),(384,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3220 : a 280 = false ∨ a 388 = false ∨ a 385 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 19 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(388,false),(385,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3221 : a 280 = false ∨ a 388 = true ∨ a 385 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 20 (by decide +kernel)
      change CNF.Clause.eval a [(280,false),(388,true),(385,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3222 : a 281 = false ∨ a 386 = false ∨ a 380 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 21 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(386,false),(380,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3223 : a 281 = false ∨ a 386 = true ∨ a 380 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 22 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(386,true),(380,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3224 : a 281 = false ∨ a 387 = false ∨ a 381 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 23 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(387,false),(381,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3226 : a 281 = false ∨ a 388 = false ∨ a 382 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 25 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(388,false),(382,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3227 : a 281 = false ∨ a 388 = true ∨ a 382 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.1.1.2) 26 (by decide +kernel)
      change CNF.Clause.eval a [(281,false),(388,true),(382,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3311 : a 292 = false ∨ a 392 = false ∨ a 380 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 30 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(392,false),(380,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3312 : a 292 = false ∨ a 392 = true ∨ a 380 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 31 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(392,true),(380,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3313 : a 292 = false ∨ a 393 = false ∨ a 381 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 32 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(393,false),(381,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3314 : a 292 = false ∨ a 393 = true ∨ a 381 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(393,true),(381,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3315 : a 292 = false ∨ a 394 = false ∨ a 382 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 34 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(394,false),(382,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3316 : a 292 = false ∨ a 394 = true ∨ a 382 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 35 (by decide +kernel)
      change CNF.Clause.eval a [(292,false),(394,true),(382,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3317 : a 293 = false ∨ a 392 = false ∨ a 368 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 36 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(392,false),(368,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3318 : a 293 = false ∨ a 392 = true ∨ a 368 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 37 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(392,true),(368,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3319 : a 293 = false ∨ a 393 = false ∨ a 369 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 38 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(393,false),(369,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3320 : a 293 = false ∨ a 393 = true ∨ a 369 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.1.2) 39 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(393,true),(369,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3321 : a 293 = false ∨ a 394 = false ∨ a 370 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 0 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(394,false),(370,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3322 : a 293 = false ∨ a 394 = true ∨ a 370 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(293,false),(394,true),(370,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3323 : a 294 = false ∨ a 392 = false ∨ a 344 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(392,false),(344,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3324 : a 294 = false ∨ a 392 = true ∨ a 344 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 3 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(392,true),(344,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3325 : a 294 = false ∨ a 393 = false ∨ a 345 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 4 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(393,false),(345,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3326 : a 294 = false ∨ a 393 = true ∨ a 345 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 5 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(393,true),(345,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3327 : a 294 = false ∨ a 394 = false ∨ a 346 = true := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 6 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(394,false),(346,true)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3328 : a 294 = false ∨ a 394 = true ∨ a 346 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.1.1.2) 7 (by decide +kernel)
      change CNF.Clause.eval a [(294,false),(394,true),(346,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3418 : a 24 = false ∨ a 25 = false ∨ a 26 = false ∨ a 27 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.2) 17 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(25,false),(26,false),(27,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3419 : a 28 = false ∨ a 29 = false ∨ a 30 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.1.2) 18 (by decide +kernel)
      change CNF.Clause.eval a [(28,false),(29,false),(30,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3442 : a 12 = false ∨ a 13 = false ∨ a 28 = false ∨ a 29 = false := by
      have hc := (Array.all_eq_true.mp e.1.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(12,false),(13,false),(28,false),(29,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3443 : a 14 = false ∨ a 15 = false ∨ a 30 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.2) 2 (by decide +kernel)
      change CNF.Clause.eval a [(14,false),(15,false),(30,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3450 : a 24 = false ∨ a 26 = false ∨ a 28 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.1.2) 9 (by decide +kernel)
      change CNF.Clause.eval a [(24,false),(26,false),(28,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3451 : a 25 = false ∨ a 27 = false ∨ a 29 = false ∨ a 31 = false := by
      have hc := (Array.all_eq_true.mp e.1.2) 10 (by decide +kernel)
      change CNF.Clause.eval a [(25,false),(27,false),(29,false),(31,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3474 : a 18 = false ∨ a 22 = false ∨ a 26 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.1.2) 33 (by decide +kernel)
      change CNF.Clause.eval a [(18,false),(22,false),(26,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3482 : a 10 = false ∨ a 14 = false ∨ a 26 = false ∨ a 30 = false := by
      have hc := (Array.all_eq_true.mp e.2) 1 (by decide +kernel)
      change CNF.Clause.eval a [(10,false),(14,false),(26,false),(30,false)] = true at hc
      simpa [CNF.Clause.eval, Bool.or_assoc] using hc
    have c3493 := step3493 a c1 c3 c10
    have c3497 := step3497 a c3493 c28
    have c3508 := step3508 a c3497 c86
    have c3529 := step3529 a c2 c315
    have c3531 := step3531 a c4 c319
    have c3534 := step3534 a c3529 c3531 c331
    have c3544 := step3544 a c3534 c391
    have c3566 := step3566 a c1 c2 c622 c629
    have c3567 := step3567 a c3566 c612
    have c3568 := step3568 a c3566 c613
    have c3569 := step3569 a c3566 c614
    have c3570 := step3570 a c3566 c615
    have c3571 := step3571 a c1 c3567 c623 c633
    have c3572 := step3572 a c3571 c316
    have c3574 := step3574 a c1 c3568 c624 c637
    have c3575 := step3575 a c3574 c320
    have c3576 := step3576 a c3575 c3572 c332
    have c3580 := step3580 a c1 c3569 c625 c641
    have c3586 := step3586 a c1 c3570 c626 c645
    have c3589 := step3589 a c3566 c657
    have c3590 := step3590 a c3566 c658
    have c3591 := step3591 a c3566 c659
    have c3592 := step3592 a c3566 c660
    have c3593 := step3593 a c2 c3 c3589 c682
    have c3594 := step3594 a c3593 c671
    have c3595 := step3595 a c3593 c672
    have c3596 := step3596 a c3593 c673
    have c3597 := step3597 a c2 c3594 c3590 c686
    have c3598 := step3598 a c3597 c13
    have c3599 := step3599 a c3598 c31
    have c3603 := step3603 a c2 c3595 c3591 c690
    have c3604 := step3604 a c3603 c35
    have c3605 := step3605 a c3604 c55
    have c3609 := step3609 a c2 c3596 c3592 c694
    have c3610 := step3610 a c3609 c111
    have c3611 := step3611 a c3610 c131
    have c3614 := step3614 a c3571 c737
    have c3615 := step3615 a c3571 c741
    have c3616 := step3616 a c3593 c759
    have c3617 := step3617 a c3593 c760
    have c3618 := step3618 a c3593 c761
    have c3620 := step3620 a c3 c4 c3616 c782
    have c3621 := step3621 a c3620 c772
    have c3622 := step3622 a c3620 c773
    have c3623 := step3623 a c3 c3621 c3617 c786
    have c3624 := step3624 a c3623 c3580 c340
    have c3625 := step3625 a c3624 c356
    have c3626 := step3626 a c3625 c3576 c392
    have c3627 := step3627 a c3626 c600 c580
    have c3629 := step3629 a c3 c3622 c3618 c790
    have c3630 := step3630 a c3629 c3586 c416
    have c3631 := step3631 a c3630 c432
    have c3632 := step3632 a c3631 c3627 c492
    have c3635 := step3635 a c3574 c833
    have c3636 := step3636 a c3574 c837
    have c3639 := step3639 a c3597 c880
    have c3640 := step3640 a c3597 c884
    have c3642 := step3642 a c4 c921
    have c3645 := step3645 a c4 c940
    have c3646 := step3646 a c3620 c946
    have c3647 := step3647 a c3620 c952
    have c3648 := step3648 a c3620 c953
    have c3650 := step3650 a c4 c3647 c974
    have c3651 := step3651 a c4 c3648 c978
    have c3652 := step3652 a c4 c3 c983
    have c3653 := step3653 a c4 c3 c984
    have c3655 := step3655 a c4 c3 c989
    have c3657 := step3657 a c3580 c1015
    have c3658 := step3658 a c3580 c1019
    have c3659 := step3659 a c3580 c1025
    have c3662 := step3662 a c3603 c1066
    have c3663 := step3663 a c3603 c1072
    have c3664 := step3664 a c3657 c3614 c1106
    have c3668 := step3668 a c3623 c1154
    have c3671 := step3671 a c3623 c1164
    have c3672 := step3672 a c3658 c3635 c1198
    have c3675 := step3675 a c3662 c3639 c1245
    have c3680 := step3680 a c4 c1349
    have c3681 := step3681 a c4 c1353
    have c3682 := step3682 a c4 c1356
    have c3684 := step3684 a c3586 c1383
    have c3685 := step3685 a c3586 c1387
    have c3686 := step3686 a c3586 c1391
    have c3689 := step3689 a c3609 c1434
    have c3690 := step3690 a c3609 c1438
    have c3691 := step3691 a c3684 c3615 c1474
    have c3695 := step3695 a c3629 c1522
    have c3698 := step3698 a c3629 c1530
    have c3699 := step3699 a c3685 c3636 c1566
    have c3702 := step3702 a c3689 c3640 c1613
    have c3707 := step3707 a c4 c1718
    have c3708 := step3708 a c4 c1721
    have c3709 := step3709 a c4 c1724
    have c3710 := step3710 a c3686 c3659 c1746
    have c3713 := step3713 a c3690 c3663 c1793
    have c3716 := step3716 a c3698 c3671 c1883
    have c3719 := step3719 a c3566 c2081 c2085
    have c3723 := step3723 a c3593 c3719 c2127
    have c3726 := step3726 a c3620 c3723 c2232
    have c3730 := step3730 a c3726 c2367
    have c3736 := step3736 a c3726 c2407
    have c3742 := step3742 a c3599 c3605 c3604 c3597 c95 c87 c53 c29 c43 c11 c3652
    have c3743 := step3743 a c3742 c310 c291
    have c3745 := step3745 a c3611 c3743 c310 c3610 c3597 c3604 c195 c185 c282 c129 c119 c3653 c3655 c11 c43 c29 c53 c85
    have c3759 := step3759 a c3599 c3604 c3603 c3597 c3668 c93 c51 c43 c39 c53 c47 c85 c33 c29 c1855 c11 c1851 c1311 c3664 c1297
    have c3762 := step3762 a c1830 c1849 c3716 c1841 c3124 c3217
    have c3763 := step3763 a c3646 c931 c2358 c3642 c3730
    have c3767 := step3767 a c3668 c1119 c1122 c2524 c3664 c2689
    have c3771 := step3771 a c1556 c2921 c1569 c2948
    have c3772 := step3772 a c3763 c424 c426 c3707 c115 c3771 c1704 c1658
    have c3776 := step3776 a c1704 c3051 c3651 c3736
    have c3785 := step3785 a c3632 c3627 c3631 c3630 c600 c3576 c3624 c446 c456 c462 c444 c484 c494 c430 c571 c426 c390 c2036 c354 c350
    have c3787 := step3787 a c424 c426 c3707 c1706 c3702
    have c3790 := step3790 a c600 c3576 c3624 c3630 c470 c1987 c1988 c424 c348 c430 c354 c488 c390 c560 c571 c388 c478 c486 c352 c428 c464 c346 c422 c448 c2036
    have c3791 := step3791 a c3630 c3627 c600 c3576 c3624 c468 c476 c428 c484 c486 c462 c571 c448 c390 c354 c348 c350 c1993 c2036 c422
    have c3793 := step3793 a c1567 c1570 c2915 c3699 c3011
    have c3794 := step3794 a c348 c350 c3680 c1338 c3675 c1188 c1199 c2583 c1205 c2679
    have c3798 := step3798 a c3630 c470 c478 c428 c3787 c3702 c430 c422 c486 c2033 c464 c448
    have c3808 := step3808 a c3776 c3763 c426 c3772 c1658 c118 c1571
    have c3817 := step3817 a c3627 c600 c3576 c3624 c484 c448 c464 c458 c486 c444 c571 c1988 c390 c348 c354
    have c3827 := step3827 a c1747 c3081 c1753 c3177
    have c3828 := step3828 a c1886 c3223 c1841 c3167
    have c3830 := step3830 a c3695 c1481 c2844 c3691 c3197
    have c3831 := step3831 a c3627 c3630 c600 c3576 c3624 c476 c486 c428 c571 c422 c390 c1989 c354 c348
    have c3832 := step3832 a c3624 c3630 c3576 c600 c466 c464 c454 c1986 c1985 c348 c422 c354 c428 c390 c478 c571
    have c3837 := step3837 a c446 c448 c3827 c3828 c3713
    have c3840 := step3840 a c3627 c600 c3576 c3624 c484 c452 c462 c464 c450 c486 c2031 c571 c350 c390 c354
    have c3844 := step3844 a c3631 c600 c3576 c3624 c3419 c454 c3790 c446 c464 c496 c560 c388 c352 c424 c426 c1989 c2035 c346
    have c3845 := step3845 a c3630 c3790 c446 c464 c3844 c430 c3831 c3817 c2033
    have c3846 := step3846 a c3419 c454 c3845
    have c3850 := step3850 a c3630 c3627 c600 c3576 c3624 c452 c464 c476 c428 c3787 c430 c484 c486 c462 c571 c450 c390 c354 c350 c2032 c422 c3702 c3709 c1706
    have c3853 := step3853 a c3631 c600 c3624 c3576 c3785 c462 c1993 c494 c348 c571 c354 c390
    have c3857 := step3857 a c1484 c3830
    have c3858 := step3858 a c3695 c1485 c1488 c2850 c3691 c3021
    have c3862 := step3862 a c426 c3787 c1658 c1556
    have c3867 := step3867 a c348 c350 c1217 c3680 c1199 c1338 c3675
    have c3869 := step3869 a c3630 c2035 c2029 c426 c454 c430 c464 c486
    have c3878 := step3878 a c3680 c1338 c1336 c1104 c1119 c1290 c1188 c3675 c1970 c3862 c1481 c1861 c1858 c137
    have c3879 := step3879 a c3610 c3632 c3631 c600 c3576 c3624 c3597 c3604 c310 c456 c424 c3707 c119 c129 c1704 c3853 c462 c147 c2021 c2023 c2025 c494 c571 c390 c354 c348 c350 c1993 c3680 c3645 c444 c43 c1336 c1338 c11 c927 c931 c53 c29 c85 c282 c187 c151 c3878 c1838 c1471 c1485 c3862 c1970 c3675 c1188 c1290 c1113 c1861 c1858 c137
    have c3887 := step3887 a c3630 c3627 c452 c464 c476 c428 c1937 c426 c1663 c422 c430 c484 c462 c450 c3709 c1706 c3702 c1567 c1570 c3699
    have c3889 := step3889 a c3708 c1710 c348 c350 c3680 c2032 c1344 c2015 c2057
    have c3891 := step3891 a c3624 c3576 c600 c3630 c3708 c1710 c3889 c354 c390 c571 c486 c430 c3787 c1567 c1570 c3699 c1653 c2057 c2006 c2015 c1669
    have c3894 := step3894 a c424 c426 c3787 c1584 c1567
    have c3895 := step3895 a c2028 c3708 c2015 c1710 c2057
    have c3901 := step3901 a c3743 c310 c3597 c3604 c125 c177 c187 c123 c282 c119 c3653 c3655 c11 c43 c29 c53 c85
    have c3905 := step3905 a c3630 c449 c1984 c1987 c454 c424 c3817 c430
    have c3906 := step3906 a c3630 c1839 c454 c2062 c3817 c3716 c430 c137 c424 c1944 c3707 c115
    have c3907 := step3907 a c3624 c3630 c3576 c600 c1796 c444 c460 c3906 c1986 c1985 c348 c424 c354 c430 c390 c486 c571
    have c3908 := step3908 a c3743 c310 c3599 c3604 c169 c121 c3901 c3846 c147 c151 c3708 c119 c115 c123 c1944 c1946 c179 c137 c282 c2075 c93 c39 c51
    have c3909 := step3909 a c3743 c310 c3604 c169 c121 c119 c115 c123 c1946 c179 c41 c282 c53 c85
    have c3914 := step3914 a c446 c448 c1763
    have c3923 := step3923 a c3599 c3597 c91 c45 c41 c39 c47 c3652 c83 c11 c29
    have c3934 := step3934 a c3668 c3664 c1851 c1861 c1858 c137
    have c3935 := step3935 a c3743 c3624 c3576 c600 c3631 c3603 c3599 c310 c3652 c1338 c43 c177 c1939 c452 c3645 c1682 c350 c1295 c1297 c147 c354 c163 c151 c390 c181 c571 c271 c494 c458 c3934 c33 c3923 c47 c3672 c93 c1202 c1246 c282 c179 c157 c139 c141 c1854 c444 c3675 c1808 c1982
    have c3936 := step3936 a c3603 c3599 c310 c1858 c1854 c33 c139 c47 c157 c93 c179 c282
    have c3937 := step3937 a c3603 c310 c3599 c3936 c141 c137 c157 c1861 c179 c33 c282 c47 c93
    have c3938 := step3938 a c3937 c147 c1856 c1859 c137
    have c3939 := step3939 a c3743 c3695 c310 c3599 c3603 c177 c3652 c43 c3935 c1665 c3691 c1849 c3938 c153 c151 c179 c147 c282 c1862 c93 c33 c47
    have c3940 := step3940 a c3603 c310 c1856 c1862 c1859 c33 c137 c49 c153 c85 c179 c282
    have c3941 := step3941 a c3597 c3695 c3631 c600 c3576 c3624 c3939 c11 c29 c452 c145 c147 c3940 c448 c1849 c464 c3850 c3691 c496 c1981 c1665 c560 c3853 c388 c450 c352 c1992 c2032 c346
    have c3942 := step3942 a c3695 c448 c1849 c3691 c1484 c1665 c1658 c2023 c148 c3850 c1980
    have c3943 := step3943 a c1484 c1665 c1658
    have c3944 := step3944 a c139 c141 c1854
    have c3945 := step3945 a c3610 c3743 c3597 c3631 c600 c3576 c3624 c310 c3603 c1704 c1567 c1571 c115 c127 c177 c3939 c11 c931 c29 c3941 c151 c3942 c3940 c3938 c41 c43 c3650 c1324 c1346 c450 c468 c496 c560 c388 c352 c3944 c155 c157 c143 c179 c1262 c282 c346 c85 c1305 c49 c33
    have c3946 := step3946 a c424 c426 c1569 c1573 c1546
    have c3947 := step3947 a c3603 c452 c468 c464 c450 c446 c3681 c3451 c43 c137 c47 c1861 c33
    have c3948 := step3948 a c1861 c1858 c137
    have c3949 := step3949 a c3603 c3624 c3576 c600 c3948 c33 c452 c470 c488 c560 c388 c352 c47 c43 c1262 c348 c346 c354 c3947 c390 c486 c571
    have c3950 := step3950 a c1993 c1992 c446 c450 c462
    have c3951 := step3951 a c3627 c3603 c3597 c3624 c3576 c600 c3948 c33 c3923 c484 c1937 c452 c3949 c83 c29 c11 c1680 c1663 c3699 c1614 c3950 c348 c354 c390 c571 c486 c468 c464 c450 c446 c1990
    have c3952 := step3952 a c3944 c151 c155 c3951 c143 c1856 c1859 c137
    have c3953 := step3953 a c140 c1747 c138 c1886 c148 c3840 c1978 c446 c3713
    have c3954 := step3954 a c1297 c1284 c1238 c1256 c3672 c3680 c39
    have c3955 := step3955 a c3599 c3604 c3597 c93 c51 c43 c39 c53 c1311 c85 c11 c29
    have c3956 := step3956 a c3604 c3597 c3955 c3652 c1305 c11 c41 c29 c53 c85
    have c3957 := step3957 a c3695 c3668 c138 c140 c1884 c1751 c3953 c2021 c2023 c3943 c3691 c1488 c1837 c1838 c1119 c3664 c1297 c3956
    have c3958 := step3958 a c310 c3599 c3603 c3597 c3944 c157 c189 c271 c3952 c187 c282 c93 c3957 c3948 c33 c49 c47 c85 c43 c29 c3652 c11
    have c3959 := step3959 a c3163 c3857 c3164 c3198 c2846 c3013 c2917 c2945 c2997 c3316 c2986 c3120 c2918 c3091 c3019 c3204 c2847
    have c3960 := step3960 a c3163 c3857 c3164 c3198 c2846 c3013 c2917 c2945 c2997 c1833 c1471 c1884 c137 c1838 c3710 c3959 c2984 c3315 c2919 c3122 c3017 c3090 c2848 c3202
    have c3961 := step3961 a c3163 c3857 c3164 c3198 c2846 c3013 c2917 c2945 c2997 c2984 c3315 c2919 c3132 c3017 c3220 c2848 c3202
    have c3962 := step3962 a c3603 c310 c3624 c3576 c600 c3631 c3163 c3857 c3164 c3198 c2846 c3013 c2917 c2945 c2997 c1830 c157 c189 c271 c83 c2021 c1595 c1935 c33 c1119 c49 c3923 c47 c85 c43 c282 c3650 c187 c1324 c151 c155 c1346 c143 c2062 c450 c1624 c1262 c1958 c348 c354 c390 c571 c494 c462 c446 c1802 c3960 c1841 c3716 c3961 c3316 c2986 c3130 c2918 c3221 c3019 c3204 c2847
    have c3965 := step3965 a c3630 c3695 c1937 c145 c147 c1679 c426 c1663 c1665 c430 c3699 c3691 c1605 c1614 c1849 c1624 c1856 c1859 c3840 c1968 c1886 c1747 c446 c3713
    have c3966 := step3966 a c3163 c3858 c3164 c2852 c3023 c2923 c2920 c2947 c2949 c2945 c2997 c3322 c3142 c2954 c3084 c2925 c3184 c3027 c2854
    have c3967 := step3967 a c1784 c3163 c3858 c3164 c2852 c3023 c2923 c2920 c2947 c2949 c2945 c2997 c1747 c3710 c3966 c3321 c3140 c2956 c3085 c2924 c3182 c3029 c2853
    have c3968 := step3968 a c3163 c3858 c3164 c2852 c3023 c2923 c2920 c2947 c2949 c2945 c2997 c3321 c3140 c2956 c3227 c2924 c3172 c3029 c2853
    have c3973 := step3973 a c3630 c3695 c3627 c600 c3576 c3624 c476 c428 c426 c1665 c422 c430 c3691 c484 c486 c1849 c571 c3944 c390 c155 c354 c348 c3950 c145 c143 c151 c1856 c1859 c137
    have c3975 := step3975 a c3163 c3207 c2512 c3164 c3208 c2514 c2681 c2585 c2613 c2665 c3316 c2664 c3120 c2586 c3091 c2687 c3214 c2515
    have c3976 := step3976 a c3668 c3164 c3163 c3664 c1115 c1122 c1834 c3207 c3208 c1274 c1838 c3710 c2512 c2514 c1205 c1736 c1784 c2665 c2681 c1178 c3713 c1971 c1201 c2585 c2613 c3975 c3315 c2662 c3122 c2587 c3090 c2685 c3212 c2516
    have c3977 := step3977 a c3163 c3767 c2588 c2615 c3164 c2526 c2691 c2591 c2617 c2613 c2665 c3140 c3327 c3085 c2624 c3182 c2592 c2527 c2697
    have c3978 := step3978 a c3680 c39 c1336 c3164 c3163 c1884 c1886 c137 c3976 c1094 c1116 c1284 c3954 c1121 c1290 c3672 c1258 c1971 c1824 c2526 c3767 c2588 c1969 c1753 c2665 c2691 c2615 c3713 c2591 c2617 c2613 c3977 c3328 c3142 c2622 c3084 c2593 c3184 c2695 c2528
    have c3979 := step3979 a c3163 c3767 c2588 c2615 c3164 c2526 c2691 c2591 c2617 c2613 c2665 c3328 c3142 c2622 c3226 c2593 c3174 c2695 c2528
    have c3980 := step3980 a c3418 c1747 c3680 c39 c1336 c3164 c3163 c1094 c1116 c1284 c3954 c1121 c1290 c3672 c1258 c1971 c1821 c2526 c3767 c2588 c1969 c1841 c2665 c2691 c2615 c3713 c2591 c2617 c2613 c3979 c3140 c3327 c3227 c2624 c3172 c2592 c2527 c2697
    have c3981 := step3981 a c3163 c3207 c2512 c3164 c3208 c2514 c2681 c2585 c2613 c2665 c3315 c2662 c3132 c2587 c3220 c2685 c3212 c2516
    have c3982 := step3982 a c310 c3604 c3603 c3668 c147 c151 c2025 c2021 c3680 c43 c3164 c3163 c155 c157 c143 c189 c271 c83 c51 c47 c39 c33 c3978 c3418 c1747 c1751 c3980 c3664 c1115 c1122 c1831 c3207 c3208 c1274 c1838 c3716 c2512 c2514 c1205 c1873 c1787 c2665 c2681 c1178 c3713 c1971 c1201 c2585 c2613 c3981 c3316 c2664 c3130 c2586 c3221 c2687 c3214 c2515
    have c3983 := step3983 a c3982 c139 c141 c3418
    have c3984 := step3984 a c3630 c3627 c600 c3576 c3624 c3597 c424 c430 c484 c1622 c451 c468 c462 c2060 c2062 c486 c446 c448 c571 c390 c354 c348 c350 c2036 c3645 c11 c927 c29 c3983
    have c3985 := step3985 a c1571 c1574 c3699
    have c3986 := step3986 a c3624 c3576 c600 c3708 c1704 c470 c488 c560 c388 c352 c2030 c2023 c1658 c931 c3645 c350 c354 c390 c571 c486 c464 c446 c1896 c141 c155 c346 c1991 c143
    have c3987 := step3987 a c3630 c600 c3576 c3624 c1939 c1937 c1935 c1927 c452 c424 c1568 c1614 c1981 c430 c3984 c450 c3708 c1704 c3985 c3986 c448 c464 c3850 c486 c2023 c571 c1658 c390 c931 c354 c3645 c350
    have c3988 := step3988 a c3624 c3576 c600 c3631 c3668 c3603 c3599 c310 c452 c3645 c350 c354 c390 c571 c494 c458 c1297 c3652 c43 c427 c448 c1851 c444 c462 c3664 c450 c33 c1990 c47 c1980 c93 c3787 c282 c1567 c179 c1681 c161 c143
    have c3992 := step3992 a c1199 c1202 c3672
    have c3993 := step3993 a c3950 c3675 c1982
    have c3994 := step3994 a c3624 c3576 c3604 c600 c3599 c3631 c310 c1939 c452 c3652 c3645 c1338 c350 c1295 c354 c390 c571 c494 c3988 c3992 c3993 c1246 c346 c3672 c352 c39 c388 c51 c560 c93 c496 c282 c468 c464 c179 c450 c446 c161 c2030 c1990 c143
    have c3995 := step3995 a c310 c3603 c3604 c3668 c41 c53 c85 c282 c179 c163 c157 c181 c139 c141 c271 c1853 c3923 c83 c448 c1851 c33 c51 c462 c3664 c39 c450 c1297 c3443
    have c3996 := step3996 a c3631 c600 c3576 c3624 c348 c354 c390 c571 c494 c468 c462 c496 c448 c560 c2036 c388 c346 c352
    have c3997 := step3997 a c3597 c3624 c3576 c600 c3631 c3994 c11 c29 c1939 c452 c348 c1246 c354 c390 c571 c494 c458 c3996 c450 c2030 c2032 c444 c1295 c1990 c3672 c145 c3995
    have c3998 := step3998 a c601 c3668 c3603 c310 c1939 c1931 c495 c3950 c583 c145 c3544 c355 c351 c1295 c1297 c1301 c3992 c3993 c1338 c3682 c2058 c2014 c1836 c1845 c3664 c33 c49 c85 c282 c179 c157 c139 c141 c1853
    have c3999 := step3999 a c3597 c3631 c600 c3576 c3624 c3994 c11 c29 c427 c431 c1939 c1670 c2013 c2023 c3997 c3998 c467 c494 c571 c390 c354 c350 c2032 c2036 c3680 c1303 c450 c1752 c1885 c1338 c1286 c3879 c3992 c1982 c3675
    have c4000 := step4000 a c3604 c310 c3668 c1939 c1935 c348 c350 c1993 c1992 c3680 c1794 c450 c43 c1336 c1338 c3785 c53 c3675 c147 c2025 c85 c1188 c3992 c282 c1290 c1284 c179 c1113 c157 c3664 c139 c1834 c3710
    have c4002 := step4002 a c139 c141 c1808
    have c4003 := step4003 a c3603 c85 c3956 c49 c33
    have c4006 := step4006 a c3627 c3624 c3576 c600 c484 c3950 c1990 c348 c450 c354 c468 c390 c486 c571
    have c4007 := step4007 a c3630 c3627 c600 c3576 c3624 c426 c430 c452 c470 c4006 c422 c428 c476 c478 c468 c571 c450 c390 c1991 c354 c348
    have c4009 := step4009 a c2031 c1295 c346 c3992 c3682 c3675 c1338
    have c4010 := step4010 a c310 c600 c3576 c3624 c3603 c3597 c1982 c145 c452 c470 c488 c560 c388 c352 c1939 c155 c143 c157 c189 c271 c4009 c450 c468 c486 c571 c390 c354 c348 c350 c3680 c3482 c43 c33 c47 c3923 c83 c1313 c29 c11
    have c4012 := step4012 a c139 c141 c3418
    have c4013 := step4013 a c125 c3901 c4010
    have c4014 := step4014 a c600 c3576 c3624 c3609 c4013 c109 c452 c470 c488 c560 c388 c352 c1939 c1982 c155 c3973 c143 c468 c4009 c450
    have c4015 := step4015 a c3627 c3630 c600 c3576 c3624 c3668 c3603 c3599 c310 c3610 c1667 c1939 c1931 c2058 c450 c468 c476 c486 c428 c571 c422 c390 c354 c348 c350 c3680 c43 c1336 c1338 c3993 c1188 c3992 c1284 c1286 c3664 c2014 c33 c1113 c2025 c47 c1290 c93 c927 c282 c3653 c187 c119 c129
    have c4016 := step4016 a c3609 c3695 c446 c4012 c4013 c109 c467 c1978 c1665 c3691 c1833 c1835 c1837 c4014 c4015 c1896 c1886 c3713 c1736 c1747 c1753
    have c4017 := step4017 a c3708 c1896 c1710 c1888 c2057
    have c4018 := step4018 a c3609 c3745 c3611 c3603 c310 c600 c3576 c3624 c3597 c446 c4012 c1974 c4013 c109 c4016 c3474 c2015 c143 c149 c155 c3948 c197 c33 c271 c4017 c450 c468 c486 c571 c390 c354 c348 c350 c3645 c3680 c11 c43 c29 c47 c83
    have c4019 := step4019 a c3745 c3609 c310 c3597 c3603 c149 c155 c3901 c187 c109 c282 c1680 c3948 c11 c33 c29 c49 c85
    have c4020 := step4020 a c3630 c3610 c3609 c1937 c1980 c446 c4012 c4018 c430 c424 c426 c3787 c3707 c1567 c1570 c119 c3699 c129 c1653 c4019 c143 c1679 c1669 c109 c3999 c123
    have c4021 := step4021 a c3785 c2030 c450
    have c4022 := step4022 a c3627 c3631 c3630 c600 c3576 c3624 c3610 c484 c494 c430 c571 c424 c3787 c390 c3707 c1556 c1567 c354 c119 c1704 c350 c129 c3645 c4019 c931 c3944 c1658 c1481
    have c4023 := step4023 a c3743 c3610 c1937 c1935 c452 c1980 c1974 c4020 c464 c3887 c449 c1794 c4021 c2023 c143 c4022 c462 c450 c3708 c3891 c119 c1874 c1888 c129 c1841 c1828 c3710 c139 c155 c4019 c177 c115 c127
    have c4024 := step4024 a c1877 c1888 c1891 c3716 c1783 c1796 c3710 c3713 c1747
    have c4025 := step4025 a c3627 c3631 c3630 c600 c3576 c3624 c3695 c3609 c1980 c1978 c1974 c452 c1935 c1937 c4023 c448 c1839 c1843 c1849 c464 c3887 c4024 c3891 c450 c462 c484 c494 c430 c571 c424 c3787 c390 c3707 c1556 c1567 c1570 c354 c119 c1704 c3699 c350 c1652 c3645 c3691 c931 c109 c1481 c1658 c123 c3999
    have c4037 := step4037 a c3695 c3609 c3668 c310 c1874 c1888 c1841 c1828 c1830 c1831 c3710 c3691 c139 c1751 c109 c1485 c157 c1838 c123 c1119 c179 c3664 c282 c1297 c3956
    have c4039 := step4039 a c1295 c346 c3992 c3675
    have c4040 := step4040 a c1658 c3862 c3985 c427 c1614
    have c4042 := step4042 a c3610 c3695 c3597 c3630 c310 c1935 c119 c129 c1704 c3945 c3691 c1483 c1680 c1833 c1642 c1646 c11 c3710 c3958 c29 c137 c430 c151 c424 c187 c3950 c282 c346 c4003
    have c4045 := step4045 a c3597 c11
    have c4046 := step4046 a c3603 c33
    have c4047 := step4047 a c3604 c51
    have c4048 := step4048 a c3604 c53
    have c4050 := step4050 a c3599 c93
    have c4052 := step4052 a c3609 c109
    have c4053 := step4053 a c3610 c127
    have c4054 := step4054 a c3610 c129
    have c4055 := step4055 a c3745 c149
    have c4057 := step4057 a c3743 c169
    have c4058 := step4058 a c3743 c177
    have c4060 := step4060 a c3611 c197
    have c4065 := step4065 a c310 c271
    have c4069 := step4069 a c310 c282
    have c4074 := step4074 a c3624 c352
    have c4075 := step4075 a c3624 c354
    have c4077 := step4077 a c3576 c388
    have c4078 := step4078 a c3576 c390
    have c4080 := step4080 a c3630 c428
    have c4081 := step4081 a c3630 c430
    have c4083 := step4083 a c3632 c456
    have c4085 := step4085 a c3627 c476
    have c4086 := step4086 a c3627 c484
    have c4087 := step4087 a c3631 c494
    have c4088 := step4088 a c3631 c496
    have c4091 := step4091 a c600 c560
    have c4093 := step4093 a c600 c571
    have c4098 := step4098 a c3668 c3664
    have c4099 := step4099 a c3695 c3691
    have c4100 := step4100 a c153 c151 c179 c147 c4069 c2032 c2070 c4050 c1297 c43 c4098 c47 c4046
    have c4101 := step4101 a c1888 c452 c448 c464 c1851 c1843 c1937 c1935 c4025 c4100 c137 c3710 c1784 c1794 c1802 c1965 c1968 c3891
    have c4102 := step4102 a c3681 c3682 c346
    have c4103 := step4103 a c4052 c3708 c119 c123 c1710 c1704 c3901 c1481 c1939 c1937 c1935 c452 c448 c1839 c1843 c464 c4088 c4091 c4077 c4074 c4102 c1338 c1344 c4025 c4101 c3451 c2068 c1979 c2015 c2023 c4024 c2057 c1966 c1967 c4040 c4039 c931 c3645
    have c4104 := step4104 a c2030 c2021 c2015 c147 c3708 c1710 c119 c4017 c2057 c1794 c4037
    have c4105 := step4105 a c4103 c4052 c3708 c119 c123 c3901 c1481 c452 c931 c1644 c3994 c3986 c424 c4081
    have c4106 := step4106 a c1666 c1481 c1937 c1935 c452 c3708 c1704 c4103 c2030 c2023 c4105 c4040 c1966 c1980 c1981 c4104 c1990 c1344 c446 c4102 c464 c4074 c4088 c4077 c4091
    have c4107 := step4107 a c468 c4088 c4091 c4077 c4074 c1970 c1981 c3707 c119 c123 c3994 c4045 c927 c29 c4000 c4075 c4078 c4093 c4087 c462 c3950 c446 c3997 c346 c4002 c147 c4003 c157 c4069 c179
    have c4108 := step4108 a c4052 c4106 c450 c1345 c4025 c4107 c1481 c3707 c427 c119 c1704 c3787 c123 c1556 c3994 c3999 c1658 c931
    have c4109 := step4109 a c3311 c3124 c3217 c3209 c2514 c2666 c3218 c3127 c3112 c3163 c2656 c2612 c3316 c2664 c3131 c2586 c3220 c2687 c3215 c2515
    have c4110 := step4110 a c3311 c3124 c3217 c3163 c2656 c2612 c3218 c3209 c3127 c2514 c3112 c2666 c4109 c3315 c2662 c3129 c2587 c3221 c2685 c3213 c2516
    have c4111 := step4111 a c3311 c4110 c3219 c3125 c3111 c2656 c2582 c2678 c3124 c3217 c3211 c2513 c2667 c3163 c2612 c3315 c2662 c3132 c2587 c3220 c2684 c3215 c2515
    have c4112 := step4112 a c3311 c2656 c3124 c2612 c2582 c3217 c2678 c3163 c4110 c3211 c3219 c2513 c3125 c2667 c3111 c4111 c3316 c2664 c3130 c2586 c3221 c2686 c3213 c2516
    have c4113 := step4113 a c4112 c3312 c3110 c3316 c2663 c3130 c2587 c3221 c2685 c3213 c2516
    have c4114 := step4114 a c4106 c450 c468 c4108 c424 c4081 c486 c4093 c4078 c4075 c350 c348 c3680 c43 c3645 c4045 c29 c4052 c125 c1345 c4025 c4086 c462 c446 c4002 c3791 c147 c157 c189 c4065 c83 c47 c4046 c1939 c4047 c1258 c3954 c1115 c1104 c1959 c1802 c1777 c4098 c1338 c3675 c3992 c927 c3901 c151 c2021 c1622 c2062 c2060 c1485 c1935 c1927 c1751 c137 c1838 c1798 c4112 c3312 c2655 c3110 c3123 c3794 c3983 c3216 c2665 c3165 c3210 c2513 c2683 c2584 c2614 c4113 c3315 c2661 c3132 c2586 c3220 c2687 c3215 c2515
    have c4115 := step4115 a c2511 c2678 c3206 c2582 c3165 c3087 c2614 c3088 c3114 c2659 c3118 c3313
    have c4116 := step4116 a c3315 c3122 c3090 c3215 c2515 c350 c348 c3680 c1338 c3675 c2687 c2586 c2661 c4115 c3794 c2667 c2655 c2682 c3311 c2584 c3112 c2660 c3313
    have c4117 := step4117 a c350 c348 c3680 c1338 c3675 c3315 c3122 c3090 c3215 c2515 c4116 c2665 c2684 c3794 c2587 c2612 c2662
    have c4118 := step4118 a c4117 c3316 c3120 c3091 c3213 c2516 c350 c348 c3680 c1338 c3675 c4115 c2664 c3794 c2586 c2655 c2686 c3311 c2667 c3112 c2682 c3313 c2584 c2660
    have c4119 := step4119 a c350 c348 c3680 c1338 c3675 c4117 c3316 c3120 c3091 c3213 c2516 c4118 c2612 c2663 c3794 c2587 c2665 c2685
    have c4120 := step4120 a c3110 c3114 c3087 c3111 c3115 c3089 c3209 c2514 c2666 c3312 c2656 c2612 c3316 c2664 c3121 c2586 c3090 c2687 c3215 c2515
    have c4121 := step4121 a c350 c348 c3680 c1338 c3675 c4119 c3110 c3111 c3114 c3312 c3115 c3087 c2656 c3089 c2612 c3209 c2514 c2666 c4120 c3315 c2662 c3119 c2587 c3091 c2685 c3213 c2516
    have c4122 := step4122 a c4106 c450 c468 c4108 c424 c4081 c486 c4093 c4078 c4075 c350 c348 c3680 c43 c3645 c4045 c29 c4052 c125 c1345 c4025 c4086 c462 c446 c4002 c3791 c147 c157 c189 c4065 c83 c47 c4046 c4047 c1338 c3901 c1485 c1481 c1939 c1935 c1258 c3675 c1959 c3954 c3992 c1802 c1115 c4098 c1834 c4114 c3710 c1753 c4121 c3163 c3987 c3087 c3110 c3114
    have c4123 := step4123 a c4106 c450 c468 c4108 c424 c4081 c486 c4093 c4078 c4075 c350 c348 c3680 c43 c3645 c4045 c29 c4052 c125 c1345 c4025 c4086 c462 c446 c4002 c3791 c147 c157 c189 c4065 c83 c47 c4046 c4047 c39 c4122 c1228 c1201 c1178 c1205 c1274 c1115 c1094 c1121 c1824 c1821 c1969 c3901 c1485 c1481 c3163 c3987 c3837 c3110
    have c4124 := step4124 a c3110 c3134 c3324 c3111 c3135 c3326 c2618 c2591 c2666 c2612 c3139 c3327 c3084 c2624 c3185 c2592 c2527 c2697
    have c4125 := step4125 a c3110 c3134 c3324 c3111 c3135 c3326 c2618 c2591 c2666 c2612 c1784 c3710 c1749 c4124 c3141 c3328 c3085 c2622 c3183 c2593 c2528 c2695
    have c4126 := step4126 a c3110 c3134 c3324 c3111 c3135 c3326 c2618 c2591 c2666 c2612 c3141 c3328 c3227 c2622 c3173 c2593 c2528 c2695
    have c4127 := step4127 a c1821 c1969 c3110 c3111 c3134 c3135 c3324 c3326 c2612 c2618 c2591 c2666 c4125 c1747 c137 c3713 c1841 c4126 c3139 c3327 c3226 c2624 c3175 c2592 c2527 c2697
    have c4128 := step4128 a c1824 c1821 c3837 c3112 c2523 c3224 c2688 c3171 c2667 c2525 c2692
    have c4129 := step4129 a c1821 c1969 c1886 c1841 c4128 c3222 c3133 c3166 c3323 c3165 c3767 c2614 c2525 c2619 c2693 c2590
    have c4130 := step4130 a c3133 c3080 c3323 c3176 c2614 c3165 c3180 c3325 c3082 c3138
    have c4131 := step4131 a c1824 c1821 c1784 c1969 c446 c4129 c3713 c1747 c3710 c4130 c3837 c3112 c2523 c3082 c2688 c3181 c2667 c2525 c2692
    have c4132 := step4132 a c1747 c3085 c3710 c3183
    have c4133 := step4133 a c4132 c3713 c1886 c3227 c1841 c3173
    have c4134 := step4134 a c1969 c3134 c4128 c3324 c2694 c2612 c2592 c2624
    have c4135 := step4135 a c1821 c1886 c1841 c4134 c3222 c3166 c3767 c2665 c4129 c2695 c2621 c2593
    have c4136 := step4136 a c3080 c4130 c3176 c2621 c3767 c2593 c2665 c2695
    have c4137 := step4137 a c1821 c1784 c1969 c446 c3140 c3327 c4133 c2528 c4135 c3713 c1747 c3710 c4136 c3134 c3324 c2612 c2624 c4131 c2592 c2694
    have c4138 := step4138 a c4137 c3328 c4131 c2622 c2696 c2593
    have c4139 := step4139 a c4137 c3328 c4138 c2612 c2623 c2616 c2592 c2589 c2697 c2665
    have c4140 := step4140 a c1747 c3084 c3710 c3185
    have c4141 := step4141 a c4106 c450 c468 c4108 c424 c4081 c486 c4093 c4078 c4075 c350 c348 c3680 c43 c3645 c4045 c29 c4052 c125 c1345 c4025 c4086 c462 c446 c4002 c3791 c147 c157 c189 c4065 c83 c47 c4046 c4047 c39 c3901 c151 c1622 c2060 c1935 c1927 c4122 c1228 c1259 c1969 c1201 c1971 c1178 c1784 c1205 c1274 c1115 c1094 c1121 c1821 c4123 c4127 c4137 c3142 c4139 c2527 c4140 c3713 c1886 c3226 c1841 c3175
    have c4142 := step4142 a c4106 c450 c4108 c424 c4081 c4086 c462 c4141 c448
    have c4143 := step4143 a c452 c426 c4081 c4086 c458 c448 c444 c3887 c4007 c1980
    have c4144 := step4144 a c426 c4081 c4086 c452 c464 c3887 c462 c486 c1980 c1981 c450 c4093 c1992 c4078 c348 c4075
    have c4145 := step4145 a c426 c4081 c4143 c4144 c446 c4016 c4007
    have c4147 := step4147 a c189 c187 c4065 c151 c83 c3948 c47 c4046
    have c4148 := step4148 a c4145 c4142 c117 c119 c1673
    have c4149 := step4149 a c448 c446 c4012 c4145 c4142 c3474 c147 c157 c4148 c4054 c3653 c3655 c4045 c43 c29 c4048 c85 c4147 c4069
    have c4150 := step4150 a c4149 c448 c446 c4012 c4145 c4142 c3474 c147 c157 c4148 c4054 c43 c1344 c4048 c3945 c1680 c4045 c29 c85 c4147 c4069
    have c4151 := step4151 a c448 c446 c1798 c1841 c3130 c3221
    have c4152 := step4152 a c446 c4149 c448 c4012 c4145 c4142 c3474 c147 c157 c4069 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c3946 c1595 c1624 c1958 c1802 c1777 c2023 c1704 c4150 c3652 c931 c3943 c4099 c1830 c1658 c1471 c1990 c1345 c1939 c4045 c29 c4147 c41 c1262 c1246 c3672 c1295 c347 c3508 c54 c34 c1119 c2021 c467 c4151 c1884 c4042 c1838 c3120 c3091
    have c4153 := step4153 a c3113 c3311 c3086 c2977 c3165 c3857 c3200 c2997 c2845 c3019 c3015 c2918 c2916 c2983 c2946
    have c4154 := step4154 a c1833 c1795 c1753 c4153 c3114 c3312 c3112 c3087 c2978 c3313 c3196 c2944 c2982 c2843 c2984 c2916 c2919 c3014 c3016 c2999
    have c4155 := step4155 a c3762 c3312 c3112 c3196 c2978 c3313 c2843 c2944 c2982 c2984 c2916 c2919 c3014 c3016 c2999
    have c4156 := step4156 a c4149 c1704 c4145 c4142 c448 c3474 c2023 c4150 c3652 c931 c1658 c3943 c4099 c3205 c2847 c446 c4012 c147 c157 c4069 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c3946 c1595 c1624 c1958 c1802 c1777 c1830 c1573 c1990 c2062 c1345 c1939 c4045 c29 c4147 c41 c1262 c1246 c3672 c1295 c347 c467 c1937 c4152 c3316 c4154 c4042 c1798 c1841 c4155 c3311 c3123 c2977 c3216 c3793 c3165 c2997 c3200 c3019 c2845 c2918 c3015 c2983 c2916 c2946
    have c4157 := step4157 a c448 c446 c1798 c1841 c3129 c3221
    have c4158 := step4158 a c446 c4149 c448 c4012 c4145 c4142 c3474 c147 c157 c4069 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c3946 c1595 c1624 c1958 c1802 c1777 c2023 c1704 c4150 c3652 c931 c3943 c4099 c1830 c1658 c1471 c1573 c1990 c1345 c1939 c4045 c29 c4147 c41 c1262 c1246 c3672 c1295 c347 c3508 c54 c34 c1119 c2021 c467 c3205 c2847 c4156 c3110 c3111 c3312 c3314 c2978 c2944 c2914 c2980 c3010 c2917 c3012 c2998 c3019 c2918 c2986 c3315 c4157 c1884 c4042 c1838 c3119 c3091
    have c4159 := step4159 a c3315 c1833 c1795 c1753 c3090 c3122 c3110 c3111 c3312 c3114 c3115 c2978 c3087 c3089 c2944 c3199 c2984 c2846 c2919 c2998 c3017
    have c4160 := step4160 a c446 c4149 c448 c4012 c4145 c4142 c3474 c147 c157 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c3946 c1595 c1624 c1958 c1802 c1777 c2023 c1704 c4150 c3652 c931 c3943 c4099 c1830 c1658 c1573 c1990 c2062 c1345 c1939 c4045 c29 c4147 c41 c1262 c1246 c3672 c1295 c347 c467 c3315 c4159 c4042 c1798 c1841 c3220 c3132 c3110 c3111 c3312 c3762 c3125 c2978 c3219 c2944 c3199 c2984 c2846 c2919 c2998 c3017
    have c4161 := step4161 a c3312 c3112 c3762 c2978 c3313 c3196 c2944 c2982 c2843 c2986 c2916 c2918 c3014 c3018 c2999
    have c4162 := step4162 a c3316 c3203 c2848 c1777 c1830 c448 c446 c1798 c1841 c3220 c3131 c4161 c3311 c3123 c2977 c3216 c3793 c3165 c2997 c3200 c3017 c2845 c2919 c3015 c2985 c2916 c2946
    have c4163 := step4163 a c3113 c3311 c3086 c2977 c3165 c3857 c3200 c2997 c2845 c3017 c3015 c2919 c2916 c2985 c2946
    have c4164 := step4164 a c446 c4149 c448 c4012 c4145 c4142 c3474 c147 c157 c4069 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c3946 c1595 c1624 c1958 c1802 c1704 c2023 c4150 c3652 c931 c1658 c1471 c3943 c4099 c1573 c1990 c2062 c1345 c1939 c4045 c29 c4147 c41 c1262 c1246 c3672 c1295 c347 c3508 c54 c34 c1119 c2021 c467 c1937 c4158 c3203 c2848 c4160 c3316 c4162 c1884 c4042 c1838 c3090 c3121 c4163 c3312 c3112 c2978 c3313 c2944 c2914 c2982 c2986 c3010 c2916 c2918 c3014 c3018 c2999
    have c4165 := step4165 a c446 c4149 c448 c4012 c4145 c4142 c3474 c147 c157 c4069 c179 c4053 c115 c4148 c4054 c189 c4065 c187 c151 c3951 c4081 c424 c1990 c1345 c3508 c4150 c3652 c4045 c29 c4147 c54 c34 c931 c1704 c2023 c3946 c1573 c3943 c1658 c1595 c4099 c1624 c1958 c1802 c4164 c3163 c3962 c3857 c3110 c3010 c3312 c2914 c2978
    have c4166 := step4166 a c3134 c3318 c3111 c3135 c3320 c2950 c2923 c2998 c2944 c1820 c1968 c1823 c3837 c3163 c1784 c448 c446 c3322 c3141 c2954 c4133 c2925 c2854 c3027
    have c4167 := step4167 a c3134 c3318 c2944 c1820 c1968 c1823 c3837 c3163 c1784 c448 c446 c3111 c3135 c3320 c2950 c2923 c2998 c4166 c3321 c3139 c2956 c2924 c3029 c2853 c4140 c3713 c1886 c3226 c1841 c3175
    have c4168 := step4168 a c1820 c1968 c1823 c3837 c2849 c3020 c3134 c3318 c4167 c3112 c3137 c3319 c2952 c2922 c2999 c2944 c3163 c1784 c448 c446 c3321 c3140 c2956 c4133 c2924 c2854 c3026
    have c4169 := step4169 a c1823 c1820 c1784 c1968 c448 c446 c3837 c3134 c3163 c2849 c3318 c3020 c2944 c4167 c3112 c3137 c3319 c2952 c2922 c2999 c4168 c3322 c3142 c2954 c2925 c3028 c2853 c4140 c3713 c1886 c3226 c1841 c3175
    have c4170 := step4170 a c4169 c3110 c1820 c1784 c1968 c448 c446 c3322 c3142 c2955 c2924 c3029 c2853 c4140 c3713 c1886 c3226 c1841 c3175
    have c4171 := step4171 a c3020 c2849 c2997 c4169 c3133 c3317 c3110 c1820 c1784 c1968 c448 c446 c3165 c2851 c3025 c2922 c2951 c2946 c4170 c3321 c3140 c2953 c4133 c2925 c2854 c3027
    have c4172 := step4172 a c4150 c3652 c4045 c29 c4149 c448 c446 c4012 c4145 c4142 c3474 c147 c157 c4148 c4054 c189 c4065 c2023 c1937 c1935 c1927 c4069 c179 c4147 c187 c4053 c41 c151 c115 c1262 c3951 c1256 c4081 c424 c1990 c2060 c4165 c1556 c1642 c3985 c3787 c1483 c1605 c1968 c1461 c1971 c1487 c1820 c4169 c3110 c3133 c3317 c3808 c2997 c4171 c3164 c3967 c2852 c3713 c3023 c1886 c2923 c1841 c2949 c3968 c2945 c3322 c3142 c2954 c3226 c2925 c3174 c3027 c2854
    have c4173 := step4173 a c4150 c3652 c4045 c29 c1939 c4172 c4003 c85 c1295 c4048 c41 c1262 c3672 c1246
    have c4174 := step4174 a c4148 c4054 c4145 c4142 c446 c448 c4012 c3474 c4149 c4173 c143 c155 c4019 c4058 c115 c4053
    have c4175 := step4175 a c1344 c1345 c4102
    have c4176 := step4176 a c452 c4174 c464 c4088 c4091 c4077 c4074 c4102 c450 c462 c4087 c4093 c4078 c4075 c348 c350 c3680
    have c4177 := step4177 a c4176 c43 c4048 c452 c4174 c464 c4088 c4091 c4077 c4074 c4175 c4025 c4148 c4054 c4145 c4142 c4083 c462 c4086 c4087 c4081 c4093 c424 c4078 c3707 c3853 c4075 c3945 c147 c348 c1680 c1993 c4045 c444 c29 c3944 c85 c157 c4069 c4147
    have c4178 := step4178 a c4145 c4142 c452 c4174 c464 c4088 c4091 c4077 c4074 c4175 c4177 c450 c3708 c3945 c1680 c931 c3965 c1704 c4148 c4054 c1937 c424 c1568 c1614 c4081 c3985 c3958 c3942
    have c4179 := step4179 a c452 c4145 c4142 c4148 c4054 c4174 c464 c4088 c4091 c4077 c4074 c4175 c4025 c4176 c43 c4048 c4177 c450 c3708 c3945 c3965 c1680 c4045 c29 c85 c4069 c4178 c1990 c1992 c348 c4075 c4078 c4093 c4087 c458 c444 c3944 c4147 c157
    have c4181 := step4181 a c4048 c85 c4069 c3944 c4147 c157
    have c4182 := step4182 a c4179 c348 c4075 c4078 c4093 c3846 c1984 c1985 c147 c446 c424 c163 c466 c4081 c488 c486 c4091 c460 c3832 c4077 c444 c3708 c4074 c119 c4102 c346 c4054 c43 c3645 c4048 c4045 c29 c85 c4069 c171 c4181 c4052 c3908 c121 c157 c115 c139 c1944
    have c4183 := step4183 a c4179 c3901 c125 c4182 c348 c4075 c4078 c4093 c2027 c143 c161 c155 c4057 c189 c139 c141 c121 c4065 c3914 c1855 c466 c4046 c478 c3923 c4080 c1950 c115 c3708 c3709 c422
    have c4184 := step4184 a c4179 c4182 c1980 c3894 c4081 c348 c4075 c4078 c4093 c3901 c4183 c448 c466 c478 c488 c4080 c4091 c4077 c4074 c4102 c346 c3869 c143 c161 c155 c139 c141 c3759 c4069 c179 c123 c119 c3708 c3709 c422
    have c4185 := step4185 a c4179 c4184 c4052 c4182 c1980 c3894 c4081 c1978 c1974 c448 c1839 c1843 c1849 c466 c4099 c488 c1484 c1665 c4091 c3708 c2028 c4077 c1704 c2023 c4074 c4175 c346 c3895 c3645 c4024 c931 c1923 c4040
    have c4186 := step4186 a c4060 c4065 c4050 c83 c4069 c29 c187 c4045 c4054 c3653 c119
    have c4187 := step4187 a c4179 c4182 c4184 c4052 c4185 c2027 c3944 c143 c155 c4055 c3948 c4046 c49 c4186 c47 c43 c3652 c3655 c4045 c119 c29 c4054 c85 c187 c4069
    have c4188 := step4188 a c4179 c119 c4054 c187 c4187 c3682 c1338 c1986 c1982 c3675 c1199 c145 c157 c155 c179 c143 c4053 c1949 c115
    have c4189 := step4189 a c4179 c4187 c3682 c1338 c1986 c1982 c3675 c1199 c4188 c139 c1950 c1948 c115 c143 c4053 c161 c179
    have c4190 := step4190 a c4179 c4187 c1986 c1982 c349 c3682 c1338 c3867 c351 c4039 c1924 c1297 c43 c1978 c1974 c4175 c1710 c4189 c4069 c4050 c47 c4046 c4098 c1831 c1834 c1851 c4024 c2027 c2057 c2015
    have c4191 := step4191 a c4179 c4187 c349 c1986 c3682 c145 c1982 c43 c1338 c3867 c4048 c4075 c351 c4078 c4039 c4093 c1925 c4190 c3653 c3708 c3709 c4045 c1663 c422 c1614 c29 c4080 c3699 c85 c478 c117 c4069 c466 c4054 c187 c446 c448 c3914 c151 c1896 c137
    have c4192 := step4192 a c4191 c454
    have c4198 := step4198 a c4191 c2058
    have c4200 := step4200 a c4191 c2062
    have c4203 := step4203 a c4192 c470
    have c4206 := step4206 a c139 c141 c1855
    have c4207 := step4207 a c4179 c147 c4055 c151 c143 c187 c1946 c4054 c117
    have c4208 := step4208 a c4179 c4207 c147 c4206 c157 c179 c3948 c4052 c3901 c123 c117 c155 c1946 c143
    have c4209 := step4209 a c424 c426 c3707
    have c4210 := step4210 a c4192 c4179 c448 c3817 c464 c1982 c486 c3867 c4093 c4075 c4078
    have c4211 := step4211 a c147 c4209 c4081 c4210 c3655 c43 c4048 c3653 c4045 c29 c85 c4069 c4206 c4208 c157 c39 c4047 c83 c4186 c4065 c151 c189 c3948 c125 c4052
    have c4212 := step4212 a c4203 c4179 c4192 c4211 c1113 c2025 c4209 c4081 c488 c4091 c4077 c4074 c3655 c1338 c1336 c3653 c927 c1203 c1940 c1290 c350 c4039 c346 c4075 c1982 c1988 c4078 c446 c4093 c464 c486
    have c4213 := step4213 a c4179 c1945 c1946 c139 c117 c157 c4054 c189
    have c4214 := step4214 a c4209 c4081 c4210 c3653 c4045 c29 c3655 c43 c147 c4211 c4046 c47 c83 c4186 c4065 c4212 c4213 c143 c161 c155 c189 c3944 c125 c4052
    have c4215 := step4215 a c4203 c4198 c4179 c3653 c3655 c4045 c43 c1338 c29 c4048 c85 c4069 c4209 c4081 c488 c4091 c4077 c4074 c4210 c4214 c3846 c2034 c3450 c2033 c145 c1982 c1301 c4039 c139 c1665 c1667 c1922 c1940 c157 c2014 c1949 c179 c1835 c117 c4099 c123 c4052
    have c4216 := step4216 a c4215 c119
    have c4220 := step4220 a c4215 c1704
    have c4221 := step4221 a c4215 c1706
    have c4222 := step4222 a c4216 c4054
    have c4223 := step4223 a c4221 c4192 c4222 c4179 c3846 c145 c1978 c1980 c1982 c3894 c3867 c4081 c4075 c4210 c4078 c3450 c4093 c139 c1747 c486 c3798 c157 c464 c1567 c189 c446 c1949 c4065 c3713 c3923 c1886 c4046 c1857
    have c4224 := step4224 a c4223 c147
    have c4231 := step4231 a c4223 c2023
    have c4233 := step4233 a c4224 c163
    have c4237 := step4237 a c4223 c4179 c4222 c1980 c143 c3894 c161 c4055 c4081 c189 c4210 c4065 c3923 c4046 c4206 c3948 c155 c4052 c3901
    have c4239 := step4239 a c4216 c4179 c4215 c4237 c123 c3909 c179 c29 c4069 c4045 c4050 c3652 c4047 c39
    have c4240 := step4240 a c4222 c4224 c4239 c4052 c189 c4065 c3923 c4046 c3652 c39 c4047 c4186 c151 c3948 c3934 c1849 c1297 c4099 c3645 c1665
    have c4241 := step4241 a c4222 c4224 c4179 c4237 c41 c4048 c4239 c4052 c4240 c4045 c29 c85 c4181 c4069 c448 c1849 c187 c179 c3905 c4099 c151 c4053 c3907 c1665
    have c4242 := step4242 a c4224 c4179 c4215 c4200 c4233 c4237 c4241 c157 c139 c141 c4002 c1944 c1796 c115 c3716 c4053 c1839 c181 c4206 c4065 c4046 c3923
    have c4245 := step4245 a c4179 c4242 c4192 c4231 c4220 c4221 c3914 c1945 c1950 c464 c1980 c1567 c1938 c4085 c4040 c3702 c4080 c422
    have c4246 := step4246 a c4224 c4179 c4215 c4223 c4052 c3901 c1481 c4045 c931 c29 c4245 c139 c157 c155 c3909 c143
    have c4247 := step4247 a c4224 c4223 c4242 c4179 c4215 c3901 c157 c155 c4057 c143 c121 c1946 c115
    have c4248 := step4248 a c4179 c4242 c4215 c4233 c4052 c4246 c3652 c4247 c139 c141 c1950 c3759 c115 c4069 c121 c171
    have c4251 := step4251 a c4248 c4242 c4179 c139 c3944 c1945 c4210 c1980 c4081 c3894
    have c4252 := step4252 a c4251 c4224 c157
    have c4256 := step4256 a c4223 c4179 c4251 c4222 c4248 c1980 c143 c3894 c4055 c155 c4081 c4186 c187 c4210 c4069 c3948 c4046 c49 c47 c85 c43 c29 c3652 c4045
    have c4259 := step4259 a c4256 c4179 c4242 c1946
    have c4260 := step4260 a c4256 c4179 c4242 c3442
    have c4268 := step4268 a c4259 c1571
    have c4273 := step4273 a c4259 c4215 c115
    have c4274 := step4274 a c4260 c348
    have c4281 := step4281 a c4273 c4053
    have c4282 := step4282 a c4274 c4075
    have c4283 := step4283 a c4281 c4058
    have c4284 := step4284 a c4281 c4252 c179
    have c4285 := step4285 a c4282 c4078
    have c4286 := step4286 a c4283 c4224 c151
    have c4287 := step4287 a c4284 c4069
    have c4288 := step4288 a c4285 c4093
    have c4292 := step4292 a c4288 c4087
    have c4294 := step4294 a c4292 c4192 c458
    have c4296 := step4296 a c4268 c4220 c4231 c4287 c4248 c4045 c931 c29 c3943 c4003 c85 c4099 c1297 c49 c1837 c4098 c4046
    have c4299 := step4299 a c4296 c3652
    have c4307 := step4307 a c4299 c43
    have c4312 := step4312 a c4307 c4248 c4281 c4286 c3938
    have c4314 := step4314 a c4312 c448
    have c4322 := step4322 a c4312 c4294 c444
    exact step4326 a c4322 c4314 c4179 c4256 c3905
#print axioms formula_unsat
end CubeCertificate
