/*!
@file
@brief Contains the declaration of the parser driver class.
*/

#ifndef VCD_PARSER_DRIVER_HPP
#define VCD_PARSER_DRIVER_HPP

#include <string>
#include <map>
#include <set>
#include <stack>
#include <limits>

#include "VCDParser.hpp"
#include "VCDTypes.hpp"
#include "VCDFile.hpp"

// The scanner keeps its state in `yyscanner`, and the parser in the driver, so
// that files can be parsed at the same time and none starts where another ended.
#define YY_DECL \
    VCDParser::parser::symbol_type scanVCD(VCDFileParser& driver, void* yyscanner)

VCDParser::parser::symbol_type yylex(VCDFileParser& driver);


/*!
@brief Class for parsing files containing CSP notation.
*/
class VCDFileParser {

    public:
        
        //! Create a new parser/
        VCDFileParser();
        virtual ~VCDFileParser();
        
        /*!
        @brief Parse the suppled file.
        @returns A handle to the parsed VCDFile object or nullptr if parsing
        fails.
        */
        VCDFile * parse_file(const std::string & filepath);
        
        //! The current file being parsed.
        std::string filepath;
        
        //! Should we debug tokenising?
        bool trace_scanning;

        //! Should we debug parsing of tokens?
        bool trace_parsing;

        //! Ignore anything before this timepoint
        VCDTime start_time;

        //! Ignore anything after this timepoint
        VCDTime end_time;

        //! Reports errors to stderr.
        void error(const VCDParser::location & l, const std::string & m);

        //! Reports errors to stderr.
        void error(const std::string & m);
    
        //! Current file being parsed and constructed.
        VCDFile * fh;
        
        //! Current stack of scopes being parsed.
        std::stack<VCDScope*> scopes;

        //! Current time in the file.
        VCDTime current_time = 0;

        //! The scanner's own state, and its place in the file.
        void* scanner = nullptr;
        VCDParser::location scan_location;
        
    protected:

        //! Utility function for starting parsing. False if there is no such file.
        bool scan_begin ();
        
        //! Utility function for stopping parsing.
        void scan_end   ();
};

#endif
